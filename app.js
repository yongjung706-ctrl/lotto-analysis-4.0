/* 로또 분석기 4.0 — 백테스트 검증 가중 엔진 + 분산 최적화 */
(function () {
  'use strict';

  const PICK = 6, MAXN = 45;
  const LS_HISTORY = 'lotto4.history';
  const LS_EXTRA = 'lotto4.extraDraws';

  const STRATEGIES = {
    blend:      { name: '혼합',       desc: '감쇠빈도 45% + 최근흐름 25% + 미출현 30%', weights: { decay: 0.45, recent: 0.25, gap: 0.30 } },
    decay:      { name: '감쇠 빈도',  desc: '최근 200회 출현에 반감기 25회 가중',        weights: { decay: 1 } },
    hot:        { name: '최근 흐름',  desc: '직전 30회 출현 빈도',                       weights: { recent: 1 } },
    gap:        { name: '미출현',     desc: '마지막 출현 이후 경과 회차',                weights: { gap: 1 } },
    contrarian: { name: '역추세',     desc: '최근 적게 나온 번호 + 오래된 번호',          weights: { decay: -0.6, gap: 0.4 } },
    random:     { name: '구조 최적화 무작위', desc: '점수 없이 균형·구조 필터·분산만 적용', weights: {} }
  };
  const STRATEGY_ORDER = ['blend', 'decay', 'hot', 'gap', 'contrarian', 'random'];

  // 이론 기대값: 게임당 평균 일치 6*6/45 = 0.8, 3개 이상 일치 ≈ 2.3834%
  const BASE_AVG = 0.8;
  const BASE_RATE3 = 2.3834;
  const BASE_RATE4 = 0.1394;

  const DEFAULT_OPTS = {
    oddMode: 'auto', sumMin: 100, sumMax: 175, maxConsec: 1, maxDecade: 3,
    disperse: true, overlapMax: 3, temperature: 0.9, candidates: 48
  };

  const state = {
    draws: [],
    history: [],
    backtest: null,
    quick: null,
    generated: null,
    picks: new Map(), // number -> 'fixed' | 'excl'
    running: false
  };

  // ---------- utilities ----------
  const $ = (sel, root) => (root || document).querySelector(sel);
  const $$ = (sel, root) => Array.from((root || document).querySelectorAll(sel));

  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function sum(arr) { return arr.reduce((s, v) => s + v, 0); }
  function ballClass(n) { return n <= 10 ? 'c1' : n <= 20 ? 'c2' : n <= 30 ? 'c3' : n <= 40 ? 'c4' : 'c5'; }
  function ballHTML(n, size) {
    return '<span class="ball ' + ballClass(n) + (size ? ' ' + size : '') + '">' + n + '</span>';
  }
  function ballsHTML(nums, extra) {
    let html = '<div class="balls' + (extra && extra.size ? ' ' + extra.size : '') + '">';
    html += nums.map(n => ballHTML(n)).join('');
    if (extra && extra.bonus != null) html += '<span class="plus">+</span>' + ballHTML(extra.bonus);
    html += '</div>';
    return html;
  }
  function fmtPct(v) { return (Math.round(v * 100) / 100).toFixed(2) + '%'; }
  function fmtDate(iso) {
    const d = new Date(iso + 'T00:00:00Z');
    if (isNaN(d)) return iso;
    return d.getUTCFullYear() + '.' + String(d.getUTCMonth() + 1).padStart(2, '0') + '.' + String(d.getUTCDate()).padStart(2, '0');
  }
  function addDays(iso, days) {
    const d = new Date(iso + 'T00:00:00Z');
    d.setUTCDate(d.getUTCDate() + days);
    return d.toISOString().slice(0, 10);
  }
  function fmtSavedAt(iso) {
    const d = new Date(iso);
    if (isNaN(d)) return iso;
    const p = x => String(x).padStart(2, '0');
    return d.getFullYear() + '.' + p(d.getMonth() + 1) + '.' + p(d.getDate()) + ' ' + p(d.getHours()) + ':' + p(d.getMinutes());
  }
  function loadJSON(key, fallback) {
    try { const raw = localStorage.getItem(key); return raw ? JSON.parse(raw) : fallback; }
    catch (e) { return fallback; }
  }
  function saveJSON(key, value) {
    try { localStorage.setItem(key, JSON.stringify(value)); return true; }
    catch (e) { toast('브라우저 저장 공간이 부족해 저장하지 못했습니다.'); return false; }
  }
  let toastTimer = null;
  function toast(msg) {
    const el = $('#toast');
    el.textContent = msg;
    el.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => el.classList.remove('show'), 2600);
  }

  // ---------- data ----------
  function loadDraws() {
    const base = (window.LOTTO_DATA && Array.isArray(window.LOTTO_DATA.draws)) ? window.LOTTO_DATA.draws.slice() : [];
    const map = new Map();
    base.forEach(d => map.set(Number(d.round), { round: Number(d.round), date: d.date, numbers: d.numbers.slice(), bonus: d.bonus }));
    const extra = loadJSON(LS_EXTRA, []);
    if (Array.isArray(extra)) {
      extra.forEach(d => {
        if (d && Number.isInteger(d.round) && d.round > 0 && Array.isArray(d.numbers) && d.numbers.length === 6) {
          if (!map.has(d.round)) map.set(d.round, { round: d.round, date: d.date, numbers: d.numbers.slice(), bonus: d.bonus });
        }
      });
    }
    state.draws = Array.from(map.values()).sort((a, b) => a.round - b.round);
  }
  function latestDraw() { return state.draws[state.draws.length - 1]; }
  function nextRound() { return latestDraw().round + 1; }

  // ---------- scoring engine ----------
  function zScores(arr) {
    let mean = 0; for (let n = 1; n <= MAXN; n++) mean += arr[n];
    mean /= MAXN;
    let varr = 0; for (let n = 1; n <= MAXN; n++) varr += (arr[n] - mean) * (arr[n] - mean);
    const sd = Math.sqrt(varr / MAXN) || 1;
    const out = new Array(MAXN + 1).fill(0);
    for (let n = 1; n <= MAXN; n++) out[n] = (arr[n] - mean) / sd;
    return out;
  }

  // hist: 이 대상 회차 이전의 당첨 데이터만 담긴 배열
  function computeFeatures(hist) {
    const len = hist.length;
    const decay = new Array(MAXN + 1).fill(0);
    const recent = new Array(MAXN + 1).fill(0);
    const gap = new Array(MAXN + 1).fill(len + 1);
    const lastSeen = new Array(MAXN + 1).fill(-1);

    for (let j = Math.max(0, len - 200); j < len; j++) {
      const w = Math.pow(0.5, (len - 1 - j) / 25);
      const nums = hist[j].numbers;
      for (let k = 0; k < nums.length; k++) decay[nums[k]] += w;
    }
    for (let j = Math.max(0, len - 30); j < len; j++) {
      const nums = hist[j].numbers;
      for (let k = 0; k < nums.length; k++) recent[nums[k]] += 1;
    }
    let seen = 0;
    for (let j = len - 1; j >= 0 && seen < MAXN; j--) {
      const nums = hist[j].numbers;
      for (let k = 0; k < nums.length; k++) {
        const n = nums[k];
        if (lastSeen[n] < 0) { lastSeen[n] = j; seen++; }
      }
    }
    for (let n = 1; n <= MAXN; n++) gap[n] = lastSeen[n] < 0 ? len + 1 : (len - 1 - lastSeen[n]);

    return { decay: zScores(decay), recent: zScores(recent), gap: zScores(gap) };
  }

  function combineScores(features, weights) {
    const scores = new Array(MAXN + 1).fill(0);
    const keys = Object.keys(weights || {});
    for (let n = 1; n <= MAXN; n++) {
      let s = 0;
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        if (features[k]) s += weights[k] * features[k][n];
      }
      scores[n] = s;
    }
    return scores;
  }

  function scoresFor(strategyKey) {
    const key = strategyKey === 'auto' ? (state.backtest ? state.backtest.best : 'blend') : strategyKey;
    const feat = computeFeatures(state.draws);
    return { key: key, scores: combineScores(feat, STRATEGIES[key].weights) };
  }

  // ---------- ticket structure ----------
  function analyzeNums(nums) {
    const s = sum(nums);
    let odd = 0, consec = 0;
    const dec = [0, 0, 0, 0, 0];
    for (let i = 0; i < nums.length; i++) {
      const n = nums[i];
      if (n % 2 === 1) odd++;
      dec[Math.floor((n - 1) / 10)]++;
      if (i > 0 && n - nums[i - 1] === 1) consec++;
    }
    return { sum: s, odd: odd, even: nums.length - odd, consec: consec, dec: dec, decadesUsed: dec.filter(c => c > 0).length };
  }

  function passesStructure(info, o) {
    if (info.sum < o.sumMin || info.sum > o.sumMax) return false;
    if (info.consec > o.maxConsec) return false;
    if (Math.max.apply(null, info.dec) > o.maxDecade) return false;
    if (o.oddMode === '3:3') return info.odd === 3;
    if (o.oddMode === 'balanced') return info.odd === 2 || info.odd === 4;
    if (o.oddMode === 'auto') return info.odd >= 2 && info.odd <= 4;
    return true;
  }

  function balanceScore(info) {
    const oddBal = 1 - Math.abs(info.odd - 3) / 3;
    const decBal = Math.min(info.decadesUsed, 4) / 4;
    const sumBal = Math.max(0, 1 - Math.abs(info.sum - 137.5) / 60);
    return 0.4 * oddBal + 0.3 * decBal + 0.3 * sumBal;
  }

  function pairKeys(nums) {
    const out = [];
    for (let i = 0; i < nums.length; i++) for (let j = i + 1; j < nums.length; j++) out.push(nums[i] + '-' + nums[j]);
    return out;
  }
  function tripleKeys(nums) {
    const out = [];
    for (let i = 0; i < nums.length; i++) for (let j = i + 1; j < nums.length; j++) for (let k = j + 1; k < nums.length; k++) out.push(nums[i] + '-' + nums[j] + '-' + nums[k]);
    return out;
  }
  function intersectCount(a, b) {
    let c = 0; for (let i = 0; i < a.length; i++) if (b.indexOf(a[i]) >= 0) c++;
    return c;
  }

  // 가중 샘플링 + 구조 필터 + 후보 토너먼트(점수·균형·새 묶음) + 분산 제약
  function generateBatch(o) {
    const opts = Object.assign({}, DEFAULT_OPTS, o);
    const fixed = Array.from(new Set(opts.fixed || [])).sort((a, b) => a - b);
    const excluded = new Set(opts.excluded || []);
    const scores = opts.scores || new Array(MAXN + 1).fill(0);
    const rng = opts.rng || Math.random;
    const count = opts.count || 5;
    const avoid = opts.avoid || new Set();
    const temp = opts.temperature;
    const candN = opts.candidates;
    const maxAttempts = candN * 14;

    if (fixed.length > PICK) return { games: [], metas: [], reason: '고정수는 최대 6개까지 선택할 수 있습니다.' };
    const pool = [];
    for (let n = 1; n <= MAXN; n++) if (fixed.indexOf(n) < 0 && !excluded.has(n)) pool.push(n);
    if (fixed.length + pool.length < PICK) return { games: [], metas: [], reason: '선택 가능한 번호가 6개 이상 필요합니다.' };

    const games = [], metas = [], gameKeys = new Set();
    const usedPairs = new Set(), usedTriples = new Set();
    const overlapLimit = Math.max(fixed.length, opts.disperse ? opts.overlapMax : PICK);

    for (let gi = 0; gi < count; gi++) {
      let best = null, bestMeta = null, bestVal = -Infinity, valid = 0;
      for (let att = 0; att < maxAttempts && valid < candN; att++) {
        const nums = fixed.slice();
        const avail = pool.slice();
        while (nums.length < PICK) {
          let total = 0;
          const ws = new Array(avail.length);
          for (let k = 0; k < avail.length; k++) {
            const w = Math.exp(scores[avail[k]] * temp);
            ws[k] = w; total += w;
          }
          let r = rng() * total, idx = 0;
          for (; idx < avail.length - 1; idx++) { r -= ws[idx]; if (r <= 0) break; }
          nums.push(avail.splice(idx, 1)[0]);
        }
        nums.sort((a, b) => a - b);
        const key = nums.join(',');
        if (gameKeys.has(key) || avoid.has(key)) continue;
        const info = analyzeNums(nums);
        if (!passesStructure(info, opts)) continue;
        if (opts.disperse && games.length) {
          let ok = true;
          for (let g = 0; g < games.length; g++) if (intersectCount(nums, games[g]) > overlapLimit) { ok = false; break; }
          if (!ok) continue;
        }
        valid++;

        const pairs = pairKeys(nums), triples = tripleKeys(nums);
        let newP = 0, newT = 0;
        for (let i = 0; i < pairs.length; i++) if (!usedPairs.has(pairs[i])) newP++;
        for (let i = 0; i < triples.length; i++) if (!usedTriples.has(triples[i])) newT++;
        const novelty = (newP / 15) * 0.7 + (newT / 20) * 0.3;
        let avgS = 0;
        for (let i = 0; i < nums.length; i++) avgS += scores[nums[i]];
        avgS /= PICK;
        const bal = balanceScore(info);
        const val = avgS * 0.55 + bal * 0.25 + novelty * 0.20;
        if (val > bestVal) {
          bestVal = val; best = nums;
          bestMeta = { sum: info.sum, odd: info.odd, even: info.even, consec: info.consec, dec: info.dec, avgScore: avgS, balance: bal, novelty: novelty };
        }
      }
      if (!best) break;
      games.push(best); metas.push(bestMeta); gameKeys.add(best.join(','));
      pairKeys(best).forEach(k => usedPairs.add(k));
      tripleKeys(best).forEach(k => usedTriples.add(k));
    }
    let reason = '';
    if (!games.length) reason = '조건이 너무 좁아 조합을 만들지 못했습니다. 합계·홀짝·고정수/제외수를 완화해 보세요.';
    else if (games.length < count) reason = '조건이 좁아 ' + count + '게임 중 ' + games.length + '게임만 생성했습니다.';
    return { games: games, metas: metas, reason: reason };
  }

  // ---------- backtest ----------
  function emptyBucket() { return { n: 0, matches: 0, ge3: 0, ge4: 0, ge5: 0, best: 0 }; }
  function addBucket(b, m) {
    b.n++; b.matches += m;
    if (m >= 3) b.ge3++;
    if (m >= 4) b.ge4++;
    if (m >= 5) b.ge5++;
    if (m > b.best) b.best = m;
  }
  function bucketStats(b) {
    return {
      n: b.n, avg: b.n ? b.matches / b.n : 0,
      rate3: b.n ? (b.ge3 / b.n) * 100 : 0,
      rate4: b.n ? (b.ge4 / b.n) * 100 : 0,
      rate5: b.n ? (b.ge5 / b.n) * 100 : 0,
      best: b.best
    };
  }

  function runBacktest() {
    const draws = state.draws, n = draws.length;
    const TOTAL = Math.min(150, Math.max(30, n - 100));
    const TRAIN = Math.round(TOTAL * 0.67);
    const HOLDOUT = TOTAL - TRAIN;
    const G = 5;
    const start = n - TOTAL;

    // 대상 회차별 특징을 미리 계산 (그 회차 이전 데이터만 사용)
    const feats = [];
    for (let i = start; i < n; i++) feats.push(computeFeatures(draws.slice(0, i)));

    const results = [];
    for (let si = 0; si < STRATEGY_ORDER.length; si++) {
      const key = STRATEGY_ORDER[si];
      const weights = STRATEGIES[key].weights;
      const train = emptyBucket(), hold = emptyBucket();
      for (let i = start; i < n; i++) {
        const scores = combineScores(feats[i - start], weights);
        const batch = generateBatch({
          scores: scores, count: G, rng: mulberry32(987654 + i * 131), candidates: 20,
          oddMode: 'auto', sumMin: 100, sumMax: 175, maxConsec: 1, maxDecade: 3, disperse: true
        });
        const actual = draws[i].numbers;
        for (let g = 0; g < batch.games.length; g++) {
          let m = 0; const t = batch.games[g];
          for (let k = 0; k < PICK; k++) if (actual.indexOf(t[k]) >= 0) m++;
          addBucket(i < start + TRAIN ? train : hold, m);
        }
      }
      const ts = bucketStats(train), hs = bucketStats(hold);
      results.push({ key: key, name: STRATEGIES[key].name, train: ts, hold: hs });
    }

    // 학습 구간 3+ 적중률 우선, 동률이면 평균 일치 → 표본 수
    let best = results[0];
    for (let i = 1; i < results.length; i++) {
      const r = results[i];
      if (r.train.rate3 > best.train.rate3 + 1e-9 ||
         (Math.abs(r.train.rate3 - best.train.rate3) < 1e-9 && r.train.avg > best.train.avg)) best = r;
    }
    return {
      results: results, best: best.key,
      window: {
        startRound: draws[start].round, endRound: draws[n - 1].round,
        total: TOTAL, train: TRAIN, holdout: HOLDOUT, games: G
      }
    };
  }

  // ---------- draw checks ----------
  function countMatches(nums, actual) {
    let m = 0; for (let i = 0; i < nums.length; i++) if (actual.indexOf(nums[i]) >= 0) m++;
    return m;
  }
  function rankOf(m, bonusHit) {
    if (m === 6) return 1;
    if (m === 5 && bonusHit) return 2;
    if (m === 5) return 3;
    if (m === 4) return 4;
    if (m === 3) return 5;
    return 0;
  }
  function drawByRound(round) {
    for (let i = state.draws.length - 1; i >= 0; i--) if (state.draws[i].round === round) return state.draws[i];
    return null;
  }
  function evaluateTicket(t) {
    const d = drawByRound(t.round);
    if (!d) return { status: 'wait', m: 0, bonusHit: false, rank: 0 };
    const m = countMatches(t.numbers, d.numbers);
    const bonusHit = d.numbers.indexOf(d.bonus) < 0 && t.numbers.indexOf(d.bonus) >= 0;
    return { status: 'done', m: m, bonusHit: bonusHit, rank: rankOf(m, bonusHit) };
  }

  // ---------- render: dashboard ----------
  function renderHeaderPill() {
    const latest = latestDraw();
    $('#data-pill').textContent = '최신 제' + latest.round + '회 · ' + fmtDate(latest.date);
  }

  function renderDashboard() {
    const draws = state.draws, latest = latestDraw(), n = draws.length;
    $('#hero-title').textContent = '제' + latest.round + '회 당첨번호';
    $('#hero-date').textContent = fmtDate(latest.date) + ' 추첨 · 보너스 번호 포함';
    $('#hero-balls').innerHTML = ballsHTML(latest.numbers, { bonus: latest.bonus, size: 'large' });

    const nr = latest.round + 1;
    $('#next-round-title').textContent = '제' + nr + '회 추첨 예정';
    $('#next-round-date').textContent = fmtDate(addDays(latest.date, 7)) + ' · 이번 주 토요일';

    $('#kpi-rounds').textContent = n.toLocaleString() + '회';
    $('#kpi-range').textContent = '제' + draws[0].round + '회 ~ 제' + latest.round + '회';

    // 최근 50회 최다 번호
    const cnt = new Array(MAXN + 1).fill(0);
    for (let j = Math.max(0, n - 50); j < n; j++) draws[j].numbers.forEach(x => cnt[x]++);
    const ranked = [];
    for (let x = 1; x <= MAXN; x++) ranked.push([x, cnt[x]]);
    ranked.sort((a, b) => b[1] - a[1] || a[0] - b[0]);
    const top = ranked.slice(0, 3);
    $('#kpi-hot').textContent = top.map(t => t[0]).join(', ');
    $('#kpi-hot-sub').textContent = '각 ' + top.map(t => t[1]).join('·') + '회 출현';

    // 저장 현황
    const hist = state.history;
    let checked = 0, hits = 0;
    hist.forEach(t => { const ev = evaluateTicket(t); if (ev.status === 'done') { checked++; if (ev.m >= 3) hits++; } });
    $('#kpi-saved').textContent = hist.length + '게임';
    $('#kpi-saved-sub').textContent = hist.length ? (checked + '게임 채점 · 3+ ' + hits + '회') : '아직 저장한 추천 없음';
    $('#history-badge').textContent = hist.length;

    if (state.backtest) {
      const b = state.backtest, best = b.results.find(r => r.key === b.best);
      $('#kpi-best').textContent = STRATEGIES[b.best].name;
      $('#kpi-best-sub').textContent = '홀드아웃 3+ ' + fmtPct(best.hold.rate3) + ' · 평균 ' + best.hold.avg.toFixed(3) + '개';
      $('#quick-strategy-note').textContent = '자동 선택 = ' + STRATEGIES[b.best].name + ' (' + STRATEGIES[b.best].desc + ')';
    } else {
      $('#kpi-best').textContent = '계산 중…';
      $('#kpi-best-sub').textContent = '워크포워드 백테스트 실행 중';
    }

    // 출현 현황
    const allCnt = new Array(MAXN + 1).fill(0);
    for (let j = 0; j < n; j++) draws[j].numbers.forEach(x => allCnt[x]++);
    let maxRecent = 1;
    for (let x = 1; x <= MAXN; x++) if (cnt[x] > maxRecent) maxRecent = cnt[x];
    let fh = '';
    for (let x = 1; x <= MAXN; x++) {
      const w = Math.max(4, Math.round((cnt[x] / maxRecent) * 100));
      fh += '<div class="freq-cell' + (cnt[x] >= maxRecent * 0.8 ? ' hot' : '') + '" title="전체 ' + allCnt[x] + '회 / 최근 50회 ' + cnt[x] + '회">' +
        '<span class="fn">' + x + '</span><span class="fc">' + allCnt[x] + '</span>' +
        '<div class="freq-bar"><i style="width:' + w + '%"></i></div></div>';
    }
    $('#freq-grid').innerHTML = fh;

    // 최근 12회
    let rows = '';
    for (let j = n - 1; j >= Math.max(0, n - 12); j--) {
      const d = draws[j], info = analyzeNums(d.numbers);
      rows += '<tr><td class="num">제' + d.round + '회</td><td>' + fmtDate(d.date) + '</td><td>' + ballsHTML(d.numbers, { size: 'small' }) + '</td>' +
        '<td>' + ballHTML(d.bonus) + '</td><td class="num">' + info.sum + '</td><td class="num">' + info.odd + ':' + info.even + '</td><td class="num">' + info.consec + '쌍</td></tr>';
    }
    $('#recent-table tbody').innerHTML = rows;
  }

  // ---------- render: quick games ----------
  function historyKeysForRound(round) {
    const set = new Set();
    state.history.forEach(t => { if (t.round === round) set.add(t.numbers.slice().sort((a, b) => a - b).join(',')); });
    return set;
  }

  function makeQuickGames() {
    const round = nextRound();
    const picked = scoresFor('auto');
    const batch = generateBatch({
      scores: picked.scores, count: 5, avoid: historyKeysForRound(round),
      oddMode: 'auto', sumMin: 100, sumMax: 175, maxConsec: 1, maxDecade: 3, disperse: true, candidates: 64
    });
    state.quick = { round: round, key: picked.key, games: batch.games, metas: batch.metas, reason: batch.reason };
    renderQuickGames();
  }

  function renderQuickGames() {
    const q = state.quick;
    const wrap = $('#quick-games');
    if (!q) { wrap.innerHTML = ''; return; }
    const saved = historyKeysForRound(q.round);
    if (!q.games.length) {
      wrap.innerHTML = '<p class="muted small">' + (q.reason || '조합을 만들지 못했습니다.') + '</p>';
      return;
    }
    wrap.innerHTML = q.games.map((nums, i) => {
      const meta = q.metas[i], key = nums.join(','), isSaved = saved.has(key);
      return '<div class="game-card"><div class="game-main">' +
        '<div class="balls">' + nums.map(x => ballHTML(x)).join('') + '</div>' +
        '<div class="game-meta"><span class="game-no">' + String.fromCharCode(65 + i) + '</span>' +
        '<span>합계 <b>' + meta.sum + '</b></span><span>홀:짝 <b>' + meta.odd + ':' + meta.even + '</b></span>' +
        '<span>연속 <b>' + meta.consec + '쌍</b></span><span>구간 <b>' + meta.dec.join('-') + '</b></span></div></div>' +
        '<div class="game-actions">' + (isSaved ? '<span class="saved-flag">저장됨</span>' :
          '<button class="btn btn-ghost btn-sm btn-save-one" data-src="quick" data-idx="' + i + '" type="button">저장</button>') + '</div></div>';
    }).join('');
  }

  // ---------- render: generator ----------
  function renderRoundOptions() {
    const sel = $('#gen-round');
    const prev = sel.value;
    const nr = nextRound();
    let html = '<option value="' + nr + '">제' + nr + '회 (추첨 예정)</option>';
    for (let r = latestDraw().round; r >= Math.max(1, latestDraw().round - 4); r--) {
      html += '<option value="' + r + '">제' + r + '회 (지난 회차 비교)</option>';
    }
    sel.innerHTML = html;
    if (prev && sel.querySelector('option[value="' + prev + '"]')) sel.value = prev;
  }

  function renderPickGrid() {
    let html = '';
    for (let n = 1; n <= MAXN; n++) {
      const st = state.picks.get(n) || '';
      html += '<button type="button" class="pick' + (st ? ' ' + st : '') + '" data-num="' + n + '">' + n + '</button>';
    }
    $('#pick-grid').innerHTML = html;
    updatePickSummary();
  }
  function updatePickSummary() {
    const fixed = [], excl = [];
    for (let n = 1; n <= MAXN; n++) {
      const st = state.picks.get(n);
      if (st === 'fixed') fixed.push(n); else if (st === 'excl') excl.push(n);
    }
    $('#fixed-list').textContent = fixed.length ? fixed.join(', ') : '없음';
    $('#excl-list').textContent = excl.length ? excl.join(', ') : '없음';
  }

  function renderGenResults() {
    const g = state.generated;
    const wrap = $('#gen-games');
    if (!g) { wrap.innerHTML = ''; return; }
    const saved = historyKeysForRound(g.round);
    $('#gen-result-count').textContent = g.games.length + '게임';
    if (!g.games.length) {
      wrap.innerHTML = '';
      $('#gen-result-note').textContent = g.reason || '조합을 만들지 못했습니다.';
      return;
    }
    $('#gen-result-note').textContent = '제' + g.round + '회 · ' + STRATEGIES[g.key].name + ' 기준 · ' + STRATEGIES[g.key].desc +
      (g.reason ? ' · ' + g.reason : '');
    wrap.innerHTML = g.games.map((nums, i) => {
      const meta = g.metas[i], key = nums.join(','), isSaved = saved.has(key);
      return '<div class="game-card"><div class="game-main">' +
        '<div class="balls">' + nums.map(x => ballHTML(x)).join('') + '</div>' +
        '<div class="game-meta"><span class="game-no">' + String.fromCharCode(65 + i) + '</span>' +
        '<span>합계 <b>' + meta.sum + '</b></span><span>홀:짝 <b>' + meta.odd + ':' + meta.even + '</b></span>' +
        '<span>연속 <b>' + meta.consec + '쌍</b></span><span>구간 <b>' + meta.dec.join('-') + '</b></span></div></div>' +
        '<div class="game-actions">' + (isSaved ? '<span class="saved-flag">저장됨</span>' :
          '<button class="btn btn-ghost btn-sm btn-save-one" data-src="gen" data-idx="' + i + '" type="button">저장</button>') + '</div></div>';
    }).join('');
  }

  // ---------- render: backtest ----------
  function renderBacktest() {
    const bt = state.backtest;
    $('#bt-loading').hidden = true;
    const res = $('#bt-result');
    res.hidden = false;
    const w = bt.window;
    $('#bt-window-tag').textContent = '제' + w.startRound + '회 ~ 제' + w.endRound + '회 · ' + w.total + '회 × ' + w.games + '게임';
    $('#bt-desc').innerHTML = '각 회차의 점수는 <b>그 회차 이전 데이터만</b>으로 계산하고, 같은 무작위 시드로 방식을 공정하게 비교합니다. ' +
      '앞선 <b>' + w.train + '회(학습)</b>에서 1위를 고르고, 뒤 <b>' + w.holdout + '회(홀드아웃)</b>에서 실제 성적을 확인합니다.';

    const best = bt.results.find(r => r.key === bt.best);
    $('#bt-best-name').textContent = STRATEGIES[bt.best].name;
    $('#bt-best-desc').textContent = STRATEGIES[bt.best].desc;
    $('#bt-best-rate').textContent = fmtPct(best.hold.rate3);
    $('#bt-best-avg').textContent = best.hold.avg.toFixed(3) + '개';

    let rows = '';
    bt.results.forEach(r => {
      const isBest = r.key === bt.best;
      rows += '<tr class="' + (isBest ? 'best-row' : '') + '"><td>' + r.name + (isBest ? ' <span class="tag">1위</span>' : '') + '</td>' +
        '<td class="num">' + r.train.avg.toFixed(3) + '</td><td class="num">' + fmtPct(r.train.rate3) + '</td>' +
        '<td class="num">' + r.hold.avg.toFixed(3) + '</td><td class="num">' + fmtPct(r.hold.rate3) + '</td>' +
        '<td class="num">' + fmtPct(r.hold.rate4) + '</td><td class="num">' + r.hold.best + '개</td></tr>';
    });
    rows += '<tr class="base-row"><td>이론 기대값 (무작위)</td><td class="num">0.800</td><td class="num">2.38%</td>' +
      '<td class="num">0.800</td><td class="num">2.38%</td><td class="num">0.14%</td><td class="num">-</td></tr>';
    $('#bt-table tbody').innerHTML = rows;
  }

  // ---------- render: history ----------
  function renderHistory() {
    const list = state.history.slice().sort((a, b) => b.round - a.round || (b.savedAt || '').localeCompare(a.savedAt || ''));
    let checked = 0, hits = 0, matchSum = 0;
    let rows = '';
    list.forEach(t => {
      const ev = evaluateTicket(t);
      let resultHTML;
      if (ev.status === 'done') {
        checked++; matchSum += ev.m;
        if (ev.m >= 3) hits++;
        if (ev.rank > 0) resultHTML = '<span class="result-win">' + ev.rank + '등 · ' + ev.m + '개 일치' + (ev.rank === 2 ? ' + 보너스' : '') + '</span>';
        else resultHTML = '<span class="result-lose">낙첨 · ' + ev.m + '개 일치</span>';
      } else {
        resultHTML = '<span class="result-wait">' + (t.round >= nextRound() ? '추첨 대기' : '결과 미확보') + '</span>';
      }
      rows += '<tr><td class="num">제' + t.round + '회</td><td>' + ballsHTML(t.numbers, { size: 'small' }) + '</td>' +
        '<td>' + t.method + '</td><td class="num">' + fmtSavedAt(t.savedAt) + '</td><td>' + resultHTML + '</td>' +
        '<td><button class="btn btn-ghost btn-sm btn-del-history" data-id="' + t.id + '" type="button">삭제</button></td></tr>';
    });
    $('#history-table tbody').innerHTML = rows || '<tr><td colspan="6" class="empty-cell">저장한 추천이 없습니다.</td></tr>';
    $('#history-empty').hidden = list.length > 0;

    $('#hs-total').textContent = state.history.length;
    $('#hs-checked').textContent = checked;
    $('#hs-hits').textContent = hits;
    $('#hs-hit-rate').textContent = checked ? '확인 완료 게임의 ' + fmtPct((hits / checked) * 100) : '아직 채점 전';
    $('#hs-avg').textContent = checked ? (matchSum / checked).toFixed(3) : '-';
    $('#history-badge').textContent = state.history.length;
  }

  function refreshAll() {
    renderHeaderPill();
    renderDashboard();
    renderRoundOptions();
    renderHistory();
    renderQuickGames();
    renderGenResults();
  }

  // ---------- actions ----------
  function saveGames(round, key, games) {
    if (!games || !games.length) { toast('저장할 조합이 없습니다.'); return 0; }
    const existing = historyKeysForRound(round);
    let added = 0;
    games.forEach(nums => {
      const sorted = nums.slice().sort((a, b) => a - b), k = sorted.join(',');
      if (existing.has(k)) return;
      existing.add(k);
      state.history.push({
        id: 't' + Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
        round: round, numbers: sorted, method: STRATEGIES[key].name, strategyKey: key,
        savedAt: new Date().toISOString()
      });
      added++;
    });
    if (!added) { toast('이미 저장된 조합입니다.'); return 0; }
    if (saveJSON(LS_HISTORY, state.history)) {
      toast('제' + round + '회 추천 ' + added + '게임을 저장했습니다.');
    }
    refreshAll();
    return added;
  }

  function handleSaveClick(btn) {
    const src = btn.getAttribute('data-src'), idx = Number(btn.getAttribute('data-idx'));
    const g = src === 'quick' ? state.quick : state.generated;
    if (!g || !g.games[idx]) return;
    saveGames(g.round, g.key, [g.games[idx]]);
  }

  function onGenerate() {
    const round = Number($('#gen-round').value);
    const count = Number($('#gen-count').value);
    const strategy = $('#gen-strategy').value;
    const oddMode = $('#gen-odd').value;
    const maxConsec = Number($('#gen-consec').value);
    const sumMin = Number($('#gen-sum-min').value);
    const sumMax = Number($('#gen-sum-max').value);
    const maxDecade = Number($('#gen-decade').value);
    const disperse = $('#gen-disperse').checked;

    const fixed = [], excluded = [];
    state.picks.forEach((st, n) => { if (st === 'fixed') fixed.push(n); else if (st === 'excl') excluded.push(n); });
    const msg = $('#gen-message');

    if (!Number.isInteger(round) || round < 1) { msg.textContent = '대상 회차를 확인해 주세요.'; return; }
    if (!Number.isInteger(sumMin) || !Number.isInteger(sumMax) || sumMin < 21 || sumMax > 255 || sumMin > sumMax) {
      msg.textContent = '합계 범위는 21~255 사이에서 최소 ≤ 최대가 되도록 입력해 주세요.'; return;
    }
    if (fixed.length > 6) { msg.textContent = '고정수는 최대 6개까지 선택할 수 있습니다.'; return; }
    if (fixed.length + (MAXN - fixed.length - excluded.length) < 6) { msg.textContent = '선택 가능한 번호가 6개 이상 필요합니다.'; return; }

    const picked = scoresFor(strategy);
    const batch = generateBatch({
      scores: picked.scores, count: count, fixed: fixed, excluded: excluded,
      oddMode: oddMode, sumMin: sumMin, sumMax: sumMax, maxConsec: maxConsec, maxDecade: maxDecade,
      disperse: disperse, avoid: historyKeysForRound(round), candidates: 64
    });
    state.generated = { round: round, key: picked.key, games: batch.games, metas: batch.metas, reason: batch.reason };
    renderGenResults();
    msg.textContent = batch.games.length ?
      '제' + round + '회 · ' + STRATEGIES[picked.key].name + ' 방식으로 ' + batch.games.length + '게임을 만들었습니다.' :
      (batch.reason || '조합을 만들지 못했습니다.');
  }

  function onAddDraw(e) {
    e.preventDefault();
    const round = Number($('#add-round').value);
    const date = $('#add-date').value;
    const nums = ($('#add-numbers').value.match(/\d+/g) || []).map(Number);
    const bonus = Number($('#add-bonus').value);
    if (!Number.isInteger(round) || round < 1) { toast('회차를 확인해 주세요.'); return; }
    if (drawByRound(round)) { toast('이미 제' + round + '회 데이터가 있습니다.'); return; }
    if (!date) { toast('추첨일을 입력해 주세요.'); return; }
    const uniq = Array.from(new Set(nums));
    if (nums.length !== 6 || uniq.length !== 6 || uniq.some(n => n < 1 || n > 45)) { toast('1~45 사이의 서로 다른 번호 6개를 입력해 주세요.'); return; }
    if (!Number.isInteger(bonus) || bonus < 1 || bonus > 45 || uniq.indexOf(bonus) >= 0) { toast('보너스 번호는 당첨번호와 겹치지 않는 1~45 번호여야 합니다.'); return; }
    if (round <= latestDraw().round) { toast('최신 회차(' + latestDraw().round + '회)보다 큰 회차만 추가할 수 있습니다.'); return; }

    const draw = { round: round, date: date, numbers: uniq.slice().sort((a, b) => a - b), bonus: bonus };
    const extra = loadJSON(LS_EXTRA, []);
    extra.push(draw);
    saveJSON(LS_EXTRA, extra);
    state.draws.push(draw);
    state.draws.sort((a, b) => a.round - b.round);
    e.target.reset();
    toast('제' + round + '회 데이터를 추가했습니다. 백테스트를 다시 계산합니다.');
    refreshAll();
    makeQuickGames();
    rerunBacktest();
  }

  function exportCSV() {
    if (!state.history.length) { toast('내보낼 이력이 없습니다.'); return; }
    const header = ['회차', '번호1', '번호2', '번호3', '번호4', '번호5', '번호6', '방식', '저장시각', '결과'];
    const lines = [header.join(',')];
    state.history.slice().sort((a, b) => a.round - b.round).forEach(t => {
      const ev = evaluateTicket(t);
      let result = '대기';
      if (ev.status === 'done') result = ev.rank > 0 ? ev.rank + '등' : '낙첨(' + ev.m + '개)';
      lines.push([t.round].concat(t.numbers).concat([t.method, t.savedAt, result]).join(','));
    });
    const blob = new Blob(['\uFEFF' + lines.join('\r\n')], { type: 'text/csv;charset=utf-8' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = '로또4_추천이력.csv';
    document.body.appendChild(a); a.click();
    setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 500);
    toast('CSV 파일을 내려받았습니다.');
  }

  async function trySync() {
    const panel = $('#update-panel');
    const note = $('#update-note');
    if (location.protocol === 'http:' || location.protocol === 'https:') {
      try {
        const res = await fetch('/api/draws', { cache: 'no-store' });
        if (!res.ok) throw new Error('HTTP ' + res.status);
        const json = await res.json();
        if (!json || !Array.isArray(json.draws)) throw new Error('형식 오류');
        let added = 0;
        json.draws.forEach(d => {
          const r = Number(d.round);
          if (Number.isInteger(r) && r > 0 && !drawByRound(r) && Array.isArray(d.numbers) && d.numbers.length === 6) {
            state.draws.push({ round: r, date: d.date, numbers: d.numbers.slice(), bonus: d.bonus });
            added++;
          }
        });
        if (added) {
          state.draws.sort((a, b) => a.round - b.round);
          refreshAll(); makeQuickGames(); rerunBacktest();
          toast('최신 회차 ' + added + '개를 반영했습니다.');
        } else {
          toast('이미 최신 회차까지 반영되어 있습니다.');
        }
        return;
      } catch (err) {
        note.textContent = '자동 최신화 서버에 연결하지 못했습니다. 아래에서 새 회차를 직접 추가할 수 있습니다.';
      }
    } else {
      note.textContent = '현재는 파일을 바로 연 오프라인 모드입니다. 새 회차는 아래 양식으로 직접 추가하면 저장되고 백테스트에 반영됩니다.';
    }
    panel.open = true;
    const latest = latestDraw();
    $('#add-round').value = latest.round + 1;
    $('#add-date').value = addDays(latest.date, 7);
    panel.scrollIntoView({ behavior: 'smooth', block: 'center' });
  }

  function switchTab(name) {
    $$('.nav-btn').forEach(b => b.classList.toggle('active', b.getAttribute('data-tab') === name));
    $$('.tab').forEach(s => s.classList.toggle('active', s.id === 'tab-' + name));
    if (name === 'history') renderHistory();
    window.scrollTo({ top: 0, behavior: 'smooth' });
  }

  function rerunBacktest() {
    if (state.running) return;
    state.running = true;
    state.backtest = null;
    $('#bt-loading').hidden = false;
    $('#bt-result').hidden = true;
    $('#bt-loading').textContent = '백테스트 계산 중… (최대 150회 × 6전략 × 5게임)';
    setTimeout(function () {
      try {
        state.backtest = runBacktest();
        renderBacktest();
        renderDashboard();
        // 자동 선택 결과가 바뀌면 대시보드 추천도 다시 계산
        makeQuickGames();
      } catch (err) {
        $('#bt-loading').textContent = '백테스트 계산 중 오류가 발생했습니다: ' + err.message;
      } finally {
        state.running = false;
      }
    }, 40);
  }

  // ---------- events ----------
  function bindEvents() {
    $$('.nav-btn').forEach(b => b.addEventListener('click', () => switchTab(b.getAttribute('data-tab'))));
    $('#btn-go-generator').addEventListener('click', () => switchTab('generator'));
    $('#btn-go-history').addEventListener('click', () => switchTab('history'));
    $('#btn-quick-pick').addEventListener('click', () => {
      switchTab('generator');
      onGenerate();
    });
    $('#btn-reroll-quick').addEventListener('click', makeQuickGames);
    $('#btn-save-quick').addEventListener('click', () => {
      if (!state.quick) return;
      saveGames(state.quick.round, state.quick.key, state.quick.games);
    });
    $('#btn-save-all').addEventListener('click', () => {
      if (!state.generated) { toast('먼저 번호를 생성해 주세요.'); return; }
      saveGames(state.generated.round, state.generated.key, state.generated.games);
    });
    $('#btn-generate').addEventListener('click', onGenerate);
    $('#btn-reset-picks').addEventListener('click', () => { state.picks.clear(); renderPickGrid(); });
    $('#pick-grid').addEventListener('click', e => {
      const btn = e.target.closest('.pick');
      if (!btn) return;
      const n = Number(btn.getAttribute('data-num'));
      const cur = state.picks.get(n) || '';
      const next = cur === '' ? 'fixed' : cur === 'fixed' ? 'excl' : '';
      if (next) state.picks.set(n, next); else state.picks.delete(n);
      renderPickGrid();
    });
    document.addEventListener('click', e => {
      const saveBtn = e.target.closest('.btn-save-one');
      if (saveBtn) { handleSaveClick(saveBtn); return; }
      const delBtn = e.target.closest('.btn-del-history');
      if (delBtn) {
        const id = delBtn.getAttribute('data-id');
        state.history = state.history.filter(t => t.id !== id);
        saveJSON(LS_HISTORY, state.history);
        refreshAll();
        toast('이력을 삭제했습니다.');
      }
    });
    $('#btn-clear-history').addEventListener('click', () => {
      if (!state.history.length) { toast('삭제할 이력이 없습니다.'); return; }
      if (!confirm('저장한 추천 이력 ' + state.history.length + '게임을 모두 삭제할까요?')) return;
      state.history = [];
      saveJSON(LS_HISTORY, state.history);
      refreshAll();
      toast('전체 이력을 삭제했습니다.');
    });
    $('#btn-export-csv').addEventListener('click', exportCSV);
    $('#btn-update').addEventListener('click', trySync);
    $('#add-draw-form').addEventListener('submit', onAddDraw);
  }

  // ---------- init ----------
  function init() {
    loadDraws();
    const h = loadJSON(LS_HISTORY, []);
    state.history = Array.isArray(h) ? h.filter(t => t && Number.isInteger(t.round) && Array.isArray(t.numbers) && t.numbers.length === 6) : [];
    if (!state.draws.length) {
      document.body.innerHTML = '<p style="padding:40px;text-align:center">당첨 데이터를 불러오지 못했습니다. data.js 파일을 확인해 주세요.</p>';
      return;
    }
    bindEvents();
    renderPickGrid();
    refreshAll();
    makeQuickGames();
    rerunBacktest();
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
