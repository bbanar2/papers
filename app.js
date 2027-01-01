/* Paper map: draws site/data.json on a canvas, with a list beside it. No dependencies. */
(() => {
  "use strict";

  const $ = (id) => document.getElementById(id);
  const app = $("app"), mapEl = $("map"), canvas = $("canvas"), ctx = canvas.getContext("2d");
  const card = $("card"), qEl = $("q"), listEl = $("list"), statusEl = $("status");
  const FONT = '"Inter", -apple-system, "Segoe UI", "Helvetica Neue", Arial, sans-serif';
  const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
  const MAX_K = 150, TAU = Math.PI * 2;

  // Colours of the page (light only, like the rest of the site). Area colours go by slot
  // (topics.yml order). The first eight are a set checked for colour-blind separation; with
  // twenty, some pairs are close, so an area is always named on the map and in the list too.
  const T = {
    bg: "#ffffff", ink: "#2d3436", ink2: "#636e72", halo: "rgba(255,255,255,0.92)",
    edge: "rgba(0,0,0,0.10)", edgeHi: "rgba(0,0,0,0.62)", link: "rgba(0,0,0,0.26)",
    colors: ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647", "#12a5c8", "#a8703c", "#7f9a1a", "#b04bc4", "#8d8478", "#0b7a75", "#e07a6a", "#86b22c", "#3f51b5", "#b3913f", "#c2407f", "#2f8fb5", "#1f3a5f"],
  };

  let D = null, W = 0, H = 0, minK = 0.01;
  const view = { k: 1, x: 0, y: 0 };            // screen = world * k + (x, y)
  let hover = -1, pinned = -1, matches = null;  // matches: Set of paper indexes, or null
  let found = [];                               // search results, best first
  const openA = new Set(), openS = new Set();   // expanded areas / subtopics in the list
  let queued = false, flying = 0, easing = 0, goal = null, fontsReady = false;
  let kP = 2;                                   // zoom at which topic dots open into paper dots
  let homeK = 1, followTimer = 0, wasHome = true;   // whole-map zoom; whether the map was last seen whole
  let hereA = -1, hereS = -1, autoA = -1, autoS = -1;   // topic marked in the list (the one last clicked on the map), and what that click opened
  let overB = -1;                               // topic dot under the mouse

  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const tint = (hex, a) => {
    const n = parseInt(hex.slice(1), 16);
    return `rgba(${n >> 16},${(n >> 8) & 255},${n & 255},${a})`;
  };
  const el = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };
  const color = (a) => T.colors[a.ci % T.colors.length];
  const swatch = (a) => { const s = el("span", "swatch"); s.style.background = color(a); return s; };
  const narrow = () => window.innerWidth <= 760;

  /* ---------- view ---------- */

  const phone = () => window.innerWidth <= 760;   // the narrow layout: map above, list below (see style.css)
  const pad = () => (phone() ? { l: 24, r: 24, t: 30, b: 12 } : { l: 60, r: 70, t: 40, b: 44 });   // room for the names around the edge
  function fit(b, lo = 0, hi = MAX_K, side = null) {   // the view that shows box b, zoom kept within [lo, hi]
    const PAD = { ...pad(), ...side };
    const w = Math.max(W - PAD.l - PAD.r, 50), h = Math.max(H - PAD.t - PAD.b, 50);
    const k = clamp(Math.min(w / (b.x1 - b.x0), h / (b.y1 - b.y0)), lo, hi);
    return { k, x: PAD.l + w / 2 - k * (b.x0 + b.x1) / 2, y: PAD.t + h / 2 - k * (b.y0 + b.y1) / 2 };
  }
  // Two levels. Whole map: areas are regions, each topic in them is one dot. Closer: a
  // topic opens into its papers.
  const levels = () => {
    const x = clamp((view.k / kP - 0.94) / 0.12, 0, 1), p = x * x * (3 - 2 * x);   // a short cross-fade: a long one looks blurred
    return { t: 1 - p, p };
  };
  const topicR = (s) => clamp(Math.min(s.r * view.k * 0.6, 6 + 3 * Math.sqrt(s.n)), phone() ? clamp(2.4 + 0.45 * Math.sqrt(s.n), 3, 6) : 5, 44);   // on screen; a phone's whole map is too small for 5px dots side by side, so there the least size is smaller and grows with the topic's papers
  const openArea = (a) => fly(fit(circleBox(a), 0, kP * 0.8));
  const openTopic = (s) => fly(fit(circleBox(s), kP * 1.25, Math.max(kP * 1.25, 60)));
  const circleBox = (c) => ({ x0: c.x - c.r, x1: c.x + c.r, y0: c.y - c.r, y1: c.y + c.r });
  function allBounds() {
    const b = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
    for (const a of D.areas) {
      b.x0 = Math.min(b.x0, a.x - a.r); b.x1 = Math.max(b.x1, a.x + a.r);
      b.y0 = Math.min(b.y0, a.y - a.r); b.y1 = Math.max(b.y1, a.y + a.r);
    }
    return b;
  }
  const split = (text) => {   // a name on two lines of about the same length
    const ws = text.split(" ");
    let best = null;
    for (let i = 1; i < ws.length; i++) {
      const ls = [ws.slice(0, i).join(" "), ws.slice(i).join(" ")], m = Math.max(ls[0].length, ls[1].length);
      if (!best || m < best.m) best = { m, ls };
    }
    return best ? best.ls : [text];
  };
  // The view of the whole map. Names of areas and topics reach past the outermost
  // circles, and more on one side of the map than the other, so fitting the circles
  // alone leaves some names against the edge. The names are placed as they will be
  // drawn, and the same clear margin is kept beyond whatever reaches furthest on each
  // side; it takes a few rounds, because the room given changes where names can go.
  function wholeMap() {
    const b = allBounds();
    if (!D) return fit(b);
    const small = phone(), m = small ? 10 : 36, keep = { ...view };
    let side = { l: m, r: m }, v = fit(b, 0, MAX_K, side);
    for (let n = 0; n < 4; n++) {
      Object.assign(view, v);
      const { glabels, tnames } = placeNames(null, !small);
      const left = b.x0 * v.k + v.x, right = b.x1 * v.k + v.x;   // the outermost circles
      let lo = left, hi = right;
      // (on a phone a name counts where it would sit centred on its circle: counting its
      // slide to the side as well costs more of the small screen than it is worth)
      for (const g of glabels) {
        lo = Math.min(lo, small ? g.mid - g.w / 2 - g.size * 1.3 : g.box[0]);
        hi = Math.max(hi, small ? g.mid + g.w / 2 + 6 : g.box[2]);
      }
      for (const t of tnames.values()) { lo = Math.min(lo, t.x - t.w / 2); hi = Math.max(hi, t.x + t.w / 2); }
      side = { l: m + left - lo, r: m + hi - right };
      v = fit(b, 0, MAX_K, side);
    }
    Object.assign(view, keep);
    return v;
  }
  function stopMotion() { cancelAnimationFrame(flying); cancelAnimationFrame(easing); goal = null; }

  function fly(to, ms = 500) {
    stopMotion();
    to.k = clamp(to.k, minK, MAX_K);
    if (still || ms === 0) { Object.assign(view, to); return redraw(); }
    // move the world point at the screen centre in a straight line, zoom on a log scale
    const from = { ...view }, t0 = performance.now();
    const c0 = { x: (W / 2 - from.x) / from.k, y: (H / 2 - from.y) / from.k };
    const c1 = { x: (W / 2 - to.x) / to.k, y: (H / 2 - to.y) / to.k };
    const step = (now) => {
      let t = clamp((now - t0) / ms, 0, 1);
      t = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
      view.k = from.k * Math.pow(to.k / from.k, t);
      view.x = W / 2 - (c0.x + (c1.x - c0.x) * t) * view.k;
      view.y = H / 2 - (c0.y + (c1.y - c0.y) * t) * view.k;
      redraw();
      if (t < 1) flying = requestAnimationFrame(step);
    };
    flying = requestAnimationFrame(step);
  }
  function zoomNow(px, py, k) {
    k = clamp(k, minK, MAX_K);
    view.x = px - (px - view.x) * (k / view.k);
    view.y = py - (py - view.y) * (k / view.k);
    view.k = k;
    redraw();
  }
  // zoom towards a point in small eased steps, so a wheel notch glides instead of jumping
  function zoomEase(px, py, f) {
    cancelAnimationFrame(flying);
    goal = { px, py, k: clamp((goal ? goal.k : view.k) * f, minK, MAX_K) };
    if (still) { zoomNow(px, py, goal.k); goal = null; return; }
    cancelAnimationFrame(easing);
    const step = () => {
      if (!goal) return;
      const next = view.k * Math.pow(goal.k / view.k, 0.22);
      if (Math.abs(goal.k / next - 1) < 0.002) { zoomNow(goal.px, goal.py, goal.k); goal = null; return; }
      zoomNow(goal.px, goal.py, next);
      easing = requestAnimationFrame(step);
    };
    easing = requestAnimationFrame(step);
  }
  function showPaper(i) {  // bring a paper into the free part of the map
    const p = D.papers[i], k = Math.max(view.k, kP * 1.25);
    // beside the card on a wide screen; in the middle on a phone, where the card is below the map
    const roomy = W > 900, mid = roomy || phone();
    fly({ k, x: (roomy ? (W - 440) / 2 : W / 2) - p.x * k, y: (mid ? H / 2 : H * 0.3) - p.y * k });
  }

  /* ---------- drawing ---------- */

  function resize() {
    const r = mapEl.getBoundingClientRect(), dpr = window.devicePixelRatio || 1;
    if (!r.width || !r.height) return;
    W = r.width; H = r.height;
    canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    if (D) {
      const whole = view.k <= homeK * 1.05;   // still showing the whole map: keep doing so at the new size
      const home = wholeMap();
      minK = home.k * 0.6; homeK = home.k; kP = Math.min(Math.max(home.k * 3.2, 10), MAX_K * 0.6);
      if (whole) Object.assign(view, home);
      redraw();
    }
  }
  function redraw() {
    clearTimeout(followTimer);
    followTimer = setTimeout(follow, 320);   // once the map has come to rest, the list catches up
    if (queued) return;
    queued = true;
    requestAnimationFrame(() => { queued = false; draw(); });
  }

  // The list changes only on a deliberate act: clicking a topic or a paper on the map shows it
  // in the list, and going back to the whole map folds the list shut. (Having the list track
  // whatever is under the mouse or in the middle of the view was tried twice: things moved in
  // the list while one was only looking around the map.)
  function follow() {
    if (!D || matches) return;
    const home = view.k <= homeK * 1.25;
    if (pinned >= 0) { if (!home) wasHome = false; return; }   // a paper is open: only note that the map has left the whole view
    if (home && !wasHome) foldList();
    wasHome = home;
  }
  function foldList() {
    if (!(openA.size || openS.size || hereA >= 0)) return;
    openA.clear(); openS.clear(); hereA = hereS = autoA = autoS = -1;
    renderList(); listEl.scrollTo({ top: 0, behavior: "auto" });
  }
  // A topic clicked on the map opens in the list.
  // One area and one topic are open in the list at a time: opening another closes the one
  // before. (Left open, earlier ones piled up and the list no longer showed where one was.)
  function only(ai, si) {
    openA.clear(); openS.clear();
    if (ai >= 0) openA.add(ai);
    if (si >= 0) openS.add(si);
  }
  // A change to the list made by clicking one of its rows: the row stays where it is on
  // screen, though rows above it may have closed.
  function keepPlace(sel, change) {
    const row = listEl.querySelector(sel), y = row ? row.getBoundingClientRect().top : null;
    change();
    const now = listEl.querySelector(sel);
    if (now && y !== null) listEl.scrollTop += now.getBoundingClientRect().top - y;
  }
  function showInList(si) {
    only(D.subtopics[si].a, si);
    hereA = autoA = D.subtopics[si].a; hereS = autoS = si;
    renderList();
    const row = listEl.querySelector(`[data-s="${si}"]`);
    if (row) row.scrollIntoView({ block: "center", behavior: still ? "auto" : "smooth" });
  }
  const dotR = () => clamp(view.k * 0.3, 2.4, 10);

  function label(text, x, y, font, fill, alpha) {
    ctx.font = font; ctx.textAlign = "center"; ctx.textBaseline = "alphabetic";
    ctx.globalAlpha = alpha;
    ctx.lineJoin = "round"; ctx.lineWidth = 4; ctx.strokeStyle = T.halo;
    ctx.strokeText(text, x, y);
    ctx.fillStyle = fill; ctx.fillText(text, x, y);
    ctx.globalAlpha = 1;
  }

  // Where the names go in the current view. Returns the area names and, when asked for,
  // the topic names that found a free place.
  function placeNames(near, withTopics) {
    const { k, x: ox, y: oy } = view, small = phone();
    const X = (p) => p.x * k + ox, Y = (p) => p.y * k + oy;
    // Group names: bold spaced capitals with a dot in the group's colour, just above the
    // group's own circle. A name slides sideways, as little as it can, only to get clear
    // of another group's name. They are placed first so that sub-group names keep clear of
    // them, and drawn last, on top.
    // On a phone the whole map is small and the names are wide beside the circles, so
    // there a name is split over two lines, the larger groups are placed first, and a
    // name that has no room above its circle goes just below it.
    const glabels = [], tnames = new Map();
    const inTurn = small ? [...D.areas].sort((a, b) => b.n - a.n) : D.areas;
    for (const a of inTurn) {
      const r = a.r * k, size = clamp(r * 0.11, small ? 9 : 12.5, 17), font = `700 ${size}px ${FONT}`, spacing = `${(size * 0.09).toFixed(1)}px`;
      const al = clamp(1.3 - r / (Math.min(W, H) * 0.9), 0.5, 1) * (near ? 0.6 : 1), text = a.name.toUpperCase();
      ctx.font = font;
      if ("letterSpacing" in ctx) ctx.letterSpacing = spacing;
      const lines = (small ? split(text) : [text]).map((t) => ({ text: t, w: ctx.measureText(t).width }));
      if ("letterSpacing" in ctx) ctx.letterSpacing = "0px";
      const w = Math.max(...lines.map((l) => l.w)), lh = size * 1.15, n = lines.length;
      const above = (a.y - a.r) * k + oy - size * 0.6 - (n - 1) * lh, below = (a.y + a.r) * k + oy + size * 1.25;   // first line's baseline
      let best = null;
      for (const y of small ? [above, below] : [above]) {
        for (const slide of small ? [0, 0.2, -0.2, 0.4, -0.4] : [0, 0.3, -0.3, 0.6, -0.6, 0.9, -0.9]) {
          const cx = X(a) + size * 0.45 + slide * w;
          const box = [cx - w / 2 - size * 1.3, y - size, cx + w / 2 + 6, y + (n - 1) * lh + size * 0.35];
          let cost = Math.abs(slide) + (y === below ? 0.15 : 0);
          for (const g of glabels) {
            const ox = Math.min(box[2], g.box[2]) - Math.max(box[0], g.box[0]), ov = Math.min(box[3], g.box[3]) - Math.max(box[1], g.box[1]);
            if (ox > 0 && ov > 0) cost += 10 + ox * ov;
          }
          if (!best || cost < best.cost) best = { cost, cx, y, box };
        }
      }
      if (small && best.cost >= 10) continue;   // no room at all: the list names every area
      if (X(a) > 0 && X(a) < W) {
        const slip = Math.max(4 - best.box[0], 0) + Math.min(W - 4 - best.box[2], 0);
        best.cx += slip; best.box[0] += slip; best.box[2] += slip;
      }
      glabels.push({ lines, lh, font, spacing, size, cx: best.cx, y: best.y, al, color: color(a), box: best.box, mid: X(a) + size * 0.45, w });
    }

    if (withTopics) {
      const placed = [];
      const order = D.subtopics.map((s, i) => i).sort((a, b) => D.subtopics[b].n - D.subtopics[a].n);
      for (const s of D.subtopics) { const r = topicR(s) + 2; placed.push([X(s) - r, Y(s) - r, X(s) + r, Y(s) + r]); }
      for (const g of glabels) placed.push(g.box);
      for (const i of order) {
        const s = D.subtopics[i], cx = X(s), cy = Y(s), r = topicR(s);
        if (cx + 60 < 0 || cy + 60 < 0 || cx - 60 > W || cy - 60 > H) continue;
        // the name: below the dot if there is room, else above, right or left of it;
        // left out only if all four places run into a dot or a name already placed
        const name = s.name || "Other", font = `500 12.5px ${FONT}`;
        ctx.font = font;
        const w = ctx.measureText(name).width, h = 14;
        const spots = [[cx, cy + r + 4 + h / 2], [cx, cy - r - 4 - h / 2], [cx + r + 6 + w / 2, cy], [cx - r - 6 - w / 2, cy]];
        const free = (m) => !(cx > 0 && cx < W && (m[0] - w / 2 < 2 || m[0] + w / 2 > W - 2)) && !placed.some((b) => m[0] - w / 2 - 3 < b[2] && m[0] + w / 2 + 3 > b[0] && m[1] - h / 2 < b[3] && m[1] + h / 2 > b[1]);
        const spot = spots.find(free) || (i === overB ? spots[0] : null);
        if (!spot) continue;
        placed.push([spot[0] - w / 2 - 3, spot[1] - h / 2, spot[0] + w / 2 + 3, spot[1] + h / 2]);
        tnames.set(i, { name, font, x: spot[0], y: spot[1], w });
      }
    }
    return { glabels, tnames };
  }

  function draw() {
    if (!D || !W || !fontsReady) return;
    const { k, x: ox, y: oy } = view, R = dotR(), L = levels();
    $("hint").hidden = L.p < 0.5;   // the hint is about papers: shown only while papers are
    const X = (p) => p.x * k + ox, Y = (p) => p.y * k + oy;
    ctx.globalAlpha = 1; ctx.globalCompositeOperation = "source-over";
    ctx.fillStyle = T.bg; ctx.fillRect(0, 0, W, H);

    // areas: a soft pool of colour behind everything
    for (const a of D.areas) {
      const cx = X(a), cy = Y(a), r = a.r * k * 1.06;
      const g = ctx.createRadialGradient(cx, cy, 0, cx, cy, r);
      g.addColorStop(0, tint(color(a), 0.16));
      g.addColorStop(0.7, tint(color(a), 0.1));
      g.addColorStop(1, tint(color(a), 0));
      ctx.fillStyle = g; ctx.beginPath(); ctx.arc(cx, cy, r, 0, TAU); ctx.fill();
      ctx.beginPath(); ctx.arc(cx, cy, a.r * k, 0, TAU);
      ctx.strokeStyle = tint(color(a), 0.6); ctx.lineWidth = 1.5; ctx.stroke();
    }

    // the paper in focus (pinned, else hovered) and the papers most like it
    const focus = pinned >= 0 ? pinned : hover;
    const near = focus >= 0 ? new Set([focus, ...D.papers[focus].nb]) : null;
    const special = near || matches;   // these papers show as dots at every level

    // links between related papers (paper level) and between related topics (topic level)
    if (L.p > 0.02) {
      ctx.beginPath();
      for (const [i, j] of D.edges) {
        const a = D.papers[i], b = D.papers[j];
        ctx.moveTo(X(a), Y(a)); ctx.lineTo(X(b), Y(b));
      }
      ctx.strokeStyle = T.edge; ctx.lineWidth = 1; ctx.globalAlpha = L.p * (special ? 0.45 : 1); ctx.stroke();
    }
    if (L.t > 0.02) {
      ctx.beginPath();
      for (const [i, j] of D.tlinks) {
        const a = D.subtopics[i], b = D.subtopics[j];
        ctx.moveTo(X(a), Y(a)); ctx.lineTo(X(b), Y(b));
      }
      ctx.strokeStyle = T.link; ctx.lineWidth = 1; ctx.globalAlpha = L.t * (special ? 0.5 : 1); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    if (focus >= 0) {
      const a = D.papers[focus];
      ctx.beginPath();
      for (const j of a.nb) { ctx.moveTo(X(a), Y(a)); ctx.lineTo(X(D.papers[j]), Y(D.papers[j])); }
      ctx.strokeStyle = T.edgeHi; ctx.lineWidth = 1.25; ctx.stroke();
    }

    // names of the areas and topics: where each one goes (see placeNames)
    const small = phone();
    let hoverName = null;
    const { glabels, tnames } = placeNames(near, L.t > 0.02 && (!small || k > homeK * 1.5));

    // topic dots: one per topic, larger with more papers, the count inside when it fits
    if (L.t > 0.02) {
      const al = L.t * (special ? 0.4 : 1);
      const order = D.subtopics.map((s, i) => i).sort((a, b) => D.subtopics[b].n - D.subtopics[a].n);
      for (const i of order) {
        const s = D.subtopics[i], cx = X(s), cy = Y(s), r = topicR(s), col = color(D.areas[s.a]);
        if (cx + 60 < 0 || cy + 60 < 0 || cx - 60 > W || cy - 60 > H) continue;
        ctx.globalAlpha = al;
        ctx.beginPath(); ctx.arc(cx, cy, r, 0, TAU); ctx.fillStyle = col; ctx.fill();
        if (i === overB) { ctx.beginPath(); ctx.arc(cx, cy, r + 4, 0, TAU); ctx.strokeStyle = T.ink; ctx.lineWidth = 2; ctx.stroke(); }
        if (r >= 9) {
          ctx.font = `600 ${r >= 14 ? 12 : 10.5}px ${FONT}`; ctx.textAlign = "center"; ctx.textBaseline = "middle";
          ctx.fillStyle = "#12151a"; ctx.fillText(String(s.n), cx, cy + 0.5);
        }
        ctx.globalAlpha = 1;
        const tn = tnames.get(i);
        if (tn && i !== overB) label(tn.name, tn.x, tn.y + 4, tn.font, T.ink2, al);
      }
      hoverName = tnames.get(overB) ? { ...tnames.get(overB), al } : null;
    }

    // Titles of the paper in focus and of its relatives. They are drawn before the dots, so
    // that no dot ends up hidden under a title (a hidden dot is hard to point at). A title
    // goes below its dot, or above, right or left of it when that place is taken; if every
    // place is taken it goes where it overlaps least, so all of them are always shown.
    if (near) {
      const size = 12, h = size + 6, placed = [];
      for (const i of near) { const p = D.papers[i]; placed.push([X(p) - R - 2, Y(p) - R - 2, X(p) + R + 2, Y(p) + R + 2]); }
      for (const i of near) {
        const p = D.papers[i], font = `${i === focus ? 600 : 500} ${size}px ${FONT}`;
        ctx.font = font;
        const text = p.t.length > 44 ? p.t.slice(0, 42).trimEnd() + "…" : p.t;
        const w = ctx.measureText(text).width, px = X(p), py = Y(p);
        let best = null;
        for (const [mx, my] of [[px, py + R + 5 + h / 2], [px, py - R - 5 - h / 2], [px + R + 8 + w / 2, py], [px - R - 8 - w / 2, py]]) {
          const cx = clamp(mx, w / 2 + 8, Math.max(w / 2 + 8, W - w / 2 - 8));
          const box = [cx - w / 2 - 4, my - h / 2, cx + w / 2 + 4, my + h / 2];
          let over = 0;
          for (const b of placed) {
            const ox = Math.min(box[2], b[2]) - Math.max(box[0], b[0]), ov = Math.min(box[3], b[3]) - Math.max(box[1], b[1]);
            if (ox > 0 && ov > 0) over += ox * ov;
          }
          if (!best || over < best.over) best = { over, cx, my, box };
          if (!over) break;
        }
        placed.push(best.box);
        label(text, best.cx, best.my + size * 0.36, font, i === focus ? T.ink : T.ink2, 1);
      }
    }

    // paper dots: all of them at the paper level; search hits and the focus at every level
    const lit = [], rest = [];
    for (let i = 0; i < D.papers.length; i++) {
      const p = D.papers[i], px = X(p), py = Y(p);
      if (px < -40 || py < -40 || px > W + 40 || py > H + 40) continue;
      if (!special) rest.push(i);
      else ((near ? near.has(i) : matches.has(i)) ? lit : rest).push(i);
    }
    const passes = special ? [[rest, L.p * (near ? 0.32 : 0.2), false], [lit, 1, true]] : [[rest, L.p, true]];
    for (const [set, alpha, glow] of passes) {
      if (alpha < 0.02 || !set.length) continue;
      ctx.globalAlpha = alpha;
      for (let ai = 0; ai < D.areas.length; ai++) {
        ctx.beginPath();
        for (const i of set) {
          const p = D.papers[i];
          if (p.a !== ai) continue;
          ctx.moveTo(X(p) + R, Y(p)); ctx.arc(X(p), Y(p), R, 0, TAU);
        }
        ctx.fillStyle = color(D.areas[ai]); ctx.fill();
        if (special && glow) { ctx.strokeStyle = T.bg; ctx.lineWidth = 1; ctx.stroke(); }
      }
    }
    ctx.globalAlpha = 1;
    if (focus >= 0) {
      const p = D.papers[focus];
      ctx.beginPath(); ctx.arc(X(p), Y(p), R + 4.5, 0, TAU);
      ctx.strokeStyle = T.ink; ctx.lineWidth = 2; ctx.stroke();
    }
    if (hover >= 0 && hover !== focus) {   // the paper under the mouse while another one is open
      const p = D.papers[hover];
      ctx.beginPath(); ctx.arc(X(p), Y(p), R + 1, 0, TAU); ctx.fillStyle = color(D.areas[p.a]); ctx.fill();
      ctx.beginPath(); ctx.arc(X(p), Y(p), R + 4, 0, TAU); ctx.strokeStyle = T.ink2; ctx.lineWidth = 1.5; ctx.stroke();
    }

    // names above the clusters, where no bubble already carries them
    if (L.p > 0.02) {
      for (const s of D.subtopics) {
        if (s.name) label(s.name, X(s), (s.y - s.r) * k + oy - 5, `500 13px ${FONT}`, T.ink, 0.85 * L.p * (near ? 0.45 : 1));
      }
    }
    // group names, where they were placed before the sub-group names
    for (const g of glabels) {
      ctx.font = g.font;
      if ("letterSpacing" in ctx) ctx.letterSpacing = g.spacing;
      g.lines.forEach((l, i) => label(l.text, g.cx, g.y + i * g.lh, g.font, T.ink, g.al));
      if ("letterSpacing" in ctx) ctx.letterSpacing = "0px";
      ctx.globalAlpha = g.al;
      ctx.beginPath(); ctx.arc(g.cx - g.lines[0].w / 2 - g.size * 0.75, g.y - g.size * 0.34, g.size * 0.3, 0, TAU); ctx.fillStyle = g.color; ctx.fill();
      ctx.globalAlpha = 1;
    }
    // the name of the topic dot under the mouse goes on last of all, so that no dot and no
    // other name covers it
    if (hoverName) label(hoverName.name, hoverName.x, hoverName.y + 4, hoverName.font, T.ink, hoverName.al);
  }

  /* ---------- picking and the card ---------- */

  function pick(px, py, touch) {   // the paper dot under a point, among the dots that are showing
    const L = levels(), focus = pinned >= 0 ? pinned : hover;
    const near = focus >= 0 ? new Set([focus, ...D.papers[focus].nb]) : null;
    const reach = Math.max(dotR() + 5, touch ? 22 : 10);
    let best = -1, bd = reach * reach;
    for (let i = 0; i < D.papers.length; i++) {
      if (L.p < 0.5 && !(near ? near.has(i) : matches && matches.has(i))) continue;
      const p = D.papers[i], dx = p.x * view.k + view.x - px, dy = p.y * view.k + view.y - py;
      const d = dx * dx + dy * dy;
      if (d <= bd) { bd = d; best = i; }
    }
    return best;
  }
  function pickBubble(px, py, touch) {   // the topic dot under a point, while topic dots are showing
    if (levels().t <= 0.5) return -1;
    let best = -1, bd = Infinity;
    D.subtopics.forEach((s, i) => {
      const d = Math.hypot(s.x * view.k + view.x - px, s.y * view.k + view.y - py);
      if (d <= topicR(s) + (touch ? 14 : 5) && d < bd) { bd = d; best = i; }
    });
    return best;
  }
  function setBubble(i) {
    if (i === overB) return;
    overB = i;
    redraw();
  }

  const safeUrl = (u) => (/^https?:\/\//i.test(u) ? u : null);

  function fillCard(i, pin) {
    const p = D.papers[i], a = D.areas[p.a];
    card.replaceChildren();
    card.classList.toggle("pinned", pin);
    if (pin) {
      const x = el("button", "close", "×");
      x.type = "button"; x.setAttribute("aria-label", "Close");
      x.addEventListener("click", unpin);
      card.append(x);
    }
    card.append(el("h2", null, p.t));
    const max = pin ? 40 : 3;
    if (p.au.length) card.append(el("p", "authors", p.au.slice(0, max).join(", ") + (p.au.length > max ? ", et al." : "")));
    const where = el("p", "where");
    where.append(swatch(a), el("span", null, [a.name, p.tn, p.d.slice(0, 4)].filter(Boolean).join("  ·  ")));
    card.append(where);
    // placed by the build, not by hand, and a close call: say so and name the runner-up
    if (p.alt) card.append(el("p", "unsure", `Placed automatically; could also be ${p.alt}.`));
    if (p.ab) card.append(el("p", "abstract", p.ab));
    if (pin) {
      const links = el("p", "links"), u = safeUrl(p.u);
      const add = (text, href) => {
        const l = el("a", null, text);
        l.href = href; l.target = "_blank"; l.rel = "noopener noreferrer";
        links.append(l);
      };
      if (u) add(p.src === "arXiv" ? "arXiv page" : "Open", u);
      if (u && p.src === "arXiv") add("PDF", u.replace("/abs/", "/pdf/"));
      if (links.children.length) card.append(links);
      if (p.nb.length) {
        card.append(el("h3", null, "Related papers"));
        for (const j of p.nb) {
          const q = D.papers[j], b = el("button", "row");
          b.type = "button";
          b.append(swatch(D.areas[q.a]), el("span", "grow", q.t), el("span", "n", q.d.slice(0, 4)));
          b.addEventListener("click", () => pin(j, true));
          card.append(b);
        }
      }
    }
    card.hidden = false;
  }

  function hoverCard(i) {
    fillCard(i, false);
    const p = D.papers[i], px = p.x * view.k + view.x, py = p.y * view.k + view.y;
    const cw = card.offsetWidth, ch = card.offsetHeight, gap = dotR() + 16;
    let left = px + gap;
    if (left + cw > W - 12) left = px - gap - cw;
    card.style.left = clamp(left, 12, Math.max(12, W - cw - 12)) + "px";
    card.style.top = clamp(py - 24, 12, Math.max(12, H - ch - 12)) + "px";
  }

  function pin(i, move) {
    pinned = i; hover = -1; $("tip").hidden = true;
    card.style.left = card.style.top = "";
    fillCard(i, true);
    card.scrollTop = 0;
    history.replaceState(null, "", "#p=" + encodeURIComponent(D.papers[i].id));
    app.classList.remove("side-open");
    if (!matches) { only(D.papers[i].a, D.papers[i].s); renderList(); }
    markRow(i);
    if (move) showPaper(i);
    redraw();
  }
  function unpin() {
    if (pinned < 0) return;
    pinned = -1; card.hidden = true; $("tip").hidden = true;
    history.replaceState(null, "", location.pathname + location.search);
    if (matches) markRow(-1); else renderList();   // the list marks the topic or area again
    redraw();
  }
  function setHover(i, withCard) {
    if (i === hover) return;
    hover = i;
    canvas.classList.toggle("over", i >= 0 && withCard);
    if (pinned < 0) { if (i >= 0 && withCard) hoverCard(i); else card.hidden = true; }
    // a card is open: say which paper is under the mouse, so that it can be picked next
    const tip = $("tip"), other = pinned >= 0 && i >= 0 && i !== pinned && withCard;
    tip.hidden = !other;
    if (other) {
      const p = D.papers[i];
      tip.textContent = p.t;
      const px = p.x * view.k + view.x, py = p.y * view.k + view.y;
      tip.style.left = clamp(px + dotR() + 12, 8, Math.max(8, W - tip.offsetWidth - 8)) + "px";
      tip.style.top = clamp(py - 14, 8, H - 40) + "px";
    }
    redraw();
  }

  /* ---------- pointer, wheel, keys ---------- */

  const pts = new Map();
  let moved = 0, pinch = 0;
  const at = (e) => { const r = canvas.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };

  canvas.addEventListener("pointerdown", (e) => {
    canvas.setPointerCapture(e.pointerId);
    pts.set(e.pointerId, at(e));
    if (pts.size === 1) moved = 0;
    pinch = 0;
    stopMotion();
  });
  canvas.addEventListener("pointermove", (e) => {
    const [px, py] = at(e);
    if (!pts.has(e.pointerId)) {
      if (e.pointerType !== "mouse") return;
      const i = pick(px, py);
      setHover(i, true);
      setBubble(i < 0 ? pickBubble(px, py) : -1);
      canvas.classList.toggle("over", i >= 0 || overB >= 0);
      return;
    }
    const [qx, qy] = pts.get(e.pointerId);
    pts.set(e.pointerId, [px, py]);
    if (pts.size === 1) {
      moved += Math.abs(px - qx) + Math.abs(py - qy);
      if (moved > 4) {
        canvas.classList.add("dragging"); setHover(-1, false);
        view.x += px - qx; view.y += py - qy; redraw();
      }
    } else if (pts.size === 2) {
      const [a, b] = [...pts.values()];
      const d = Math.hypot(a[0] - b[0], a[1] - b[1]);
      if (pinch) zoomNow((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, view.k * d / pinch);
      pinch = d; moved = 99;
    }
  });
  const release = (e) => {
    if (!pts.delete(e.pointerId)) return;
    canvas.classList.remove("dragging");
    pinch = 0;
    if (e.type === "pointerup" && pts.size === 0 && moved <= 4) {
      const touch = e.pointerType !== "mouse", [px, py] = at(e), i = pick(px, py, touch), b = i < 0 ? pickBubble(px, py, touch) : -1;
      if (i >= 0) pin(i, false);
      else if (b >= 0) { setBubble(-1); openTopic(D.subtopics[b]); showInList(b); }
      else unpin();
    }
  };
  canvas.addEventListener("pointerup", release);
  canvas.addEventListener("pointercancel", release);
  canvas.addEventListener("pointerleave", () => { if (!pts.size) { setHover(-1, false); setBubble(-1); } });

  // Trackpad: two fingers move the map, pinch zooms. Mouse wheel: zooms, gently.
  // (A trackpad reports wheelDeltaY as exactly -3 * deltaY; a mouse wheel does not.)
  canvas.addEventListener("wheel", (e) => {
    e.preventDefault();
    const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? H : 1;
    const dx = e.deltaX * unit, dy = e.deltaY * unit;
    const trackpad = e.wheelDeltaY !== undefined && e.wheelDeltaY !== 0
      ? e.wheelDeltaY === -3 * e.deltaY
      : e.deltaMode === 0 && (e.deltaX !== 0 || Math.abs(e.deltaY) < 40);
    const [px, py] = at(e);
    if (e.ctrlKey || e.metaKey) {            // pinch, or Ctrl/Cmd + scroll
      stopMotion();
      zoomNow(px, py, view.k * Math.exp(-clamp(dy, -60, 60) * 0.01));
    } else if (trackpad) {
      stopMotion();
      view.x -= dx; view.y -= dy; redraw();
    } else {
      zoomEase(px, py, Math.exp(-clamp(dy, -100, 100) * 0.0022));
    }
    setHover(-1, false);
  }, { passive: false });
  canvas.addEventListener("dblclick", (e) => zoomEase(...at(e), 1.9));

  $("zin").addEventListener("click", () => zoomEase(W / 2, H / 2, 1.6));
  $("zout").addEventListener("click", () => zoomEase(W / 2, H / 2, 1 / 1.6));
  $("zfit").addEventListener("click", () => {
    if (phone() && pinned >= 0) unpin();   // back to the whole map: close the paper, which would keep the map dimmed under its card
    if (!matches && pinned < 0) foldList();   // and fold the list at once, without waiting for the map to arrive
    fly(wholeMap());
  });
  $("menu").addEventListener("click", () => app.classList.toggle("side-open"));
  $("sideclose").addEventListener("click", () => app.classList.remove("side-open"));
  canvas.addEventListener("pointerdown", () => app.classList.remove("side-open"));   // touching the map puts the list away

  document.addEventListener("keydown", (e) => {
    if (e.target === qEl || e.metaKey || e.ctrlKey || e.altKey) return;
    if (e.key === "/") { e.preventDefault(); app.classList.add("side-open"); qEl.focus(); qEl.select(); }
    else if (e.key === "Escape") { unpin(); app.classList.remove("side-open"); }
    else if (e.key === "+" || e.key === "=") zoomEase(W / 2, H / 2, 1.6);
    else if (e.key === "-") zoomEase(W / 2, H / 2, 1 / 1.6);
    else if (e.key === "0") fly(wholeMap());
  });

  /* ---------- the list: areas > subtopics > papers, or search results ---------- */

  function paperRow(i, hit) {
    const p = D.papers[i], b = el("button", "row row--paper" + (hit ? " row--hit" : ""));
    b.type = "button"; b.dataset.i = i;
    if (hit) { b.style.paddingLeft = "8px"; b.append(swatch(D.areas[p.a])); }
    b.append(el("span", "grow", p.t), el("span", "n", p.d.slice(0, 4)));
    b.addEventListener("click", () => pin(i, true));
    b.addEventListener("mouseenter", () => setHover(i, false));
    b.addEventListener("mouseleave", () => setHover(-1, false));
    if (i === pinned) b.classList.add("active");
    return b;
  }

  function renderList() {
    listEl.replaceChildren();
    if (matches) {
      if (!found.length) { listEl.append(el("p", "empty", "No papers match.")); return; }
      for (const i of found.slice(0, 200)) listEl.append(paperRow(i, true));
      if (found.length > 200) listEl.append(el("p", "empty", `${found.length - 200} more: add a word to narrow it down.`));
      return;
    }
    D.order.forEach((ai) => {   // groups in the order the map reads, left to right
      const a = D.areas[ai];
      const head = el("button", "row row--area" + (openA.has(ai) ? " open" : "") + (ai === hereA && hereS < 0 && pinned < 0 ? " here" : ""));
      head.dataset.a = ai;
      head.type = "button"; head.setAttribute("aria-expanded", openA.has(ai));
      head.append(el("span", "chev", "▶"), swatch(a), el("span", "grow", a.name), el("span", "n", a.n));
      head.addEventListener("click", () => keepPlace(`[data-a="${ai}"]`, () => {
        if (openA.has(ai)) only(-1, -1); else { only(ai, -1); openArea(a); }
        renderList();
      }));
      listEl.append(head);
      if (!openA.has(ai)) return;
      D.subtopics.forEach((s, si) => {
        if (s.a !== ai) return;
        const sub = el("button", "row row--sub" + (openS.has(si) ? " open" : "") + (si === hereS && pinned < 0 ? " here" : ""));
        sub.dataset.s = si;
        sub.type = "button"; sub.setAttribute("aria-expanded", openS.has(si));
        sub.append(el("span", "chev", "▶"), el("span", "grow", s.name || "Other"), el("span", "n", s.n));
        sub.addEventListener("click", () => keepPlace(`[data-s="${si}"]`, () => {
          if (openS.has(si)) only(ai, -1); else { only(ai, si); openTopic(s); }
          renderList();
        }));
        listEl.append(sub);
        if (openS.has(si)) for (const i of D.bySub[si]) listEl.append(paperRow(i, false));
      });
    });
  }
  function markRow(i) {
    for (const r of listEl.querySelectorAll(".row--paper.active")) r.classList.remove("active");
    const row = i >= 0 ? listEl.querySelector(`.row--paper[data-i="${i}"]`) : null;
    if (row) { row.classList.add("active"); row.scrollIntoView({ block: "center" }); }
  }

  function search() {
    const words = qEl.value.toLowerCase().split(/\s+/).filter(Boolean);
    found = [];
    if (!words.length) { matches = null; setCount(); renderList(); return redraw(); }
    const scored = [];
    D.papers.forEach((p, i) => {
      let score = 0;
      for (const w of words) {
        const s = (p.h[0].includes(w) ? 3 : 0) + (p.h[1].includes(w) ? 2 : 0) + (p.h[2].includes(w) ? 1 : 0);
        if (!s) return;
        score += s;
      }
      scored.push([score, i]);
    });
    scored.sort((a, b) => b[0] - a[0] || a[1] - b[1]);   // papers are already newest first
    found = scored.map((s) => s[1]);
    matches = new Set(found);
    setCount(); renderList(); listEl.scrollTop = 0; redraw();
  }
  function setCount() {
    const n = D.papers.length || D.total;   // the total is known before the papers have arrived
    $("count").textContent = matches
      ? `${found.length} of ${n} papers match`
      : `${n} papers · ${D.areas.length} areas · ${D.subtopics.filter((s) => s.name).length} topics`;
  }
  qEl.addEventListener("input", search);
  qEl.addEventListener("keydown", (e) => {
    if (e.key === "Enter" && found.length) { pin(found[0], true); qEl.blur(); }
    else if (e.key === "Escape") { qEl.value = ""; search(); qEl.blur(); }
  });

  /* ---------- start ---------- */

  // The page starts in two steps. The areas, the topics and the lines between them are
  // written into the page itself, so the map can be drawn the moment the page arrives.
  // The papers (their dots, titles, authors and links) are a much larger file that follows
  // in the background: until it lands the list shows areas and topics with their counts.
  function start(core) {
    D = core;
    D.papers = []; D.edges = [];
    D.total = D.areas.reduce((n, a) => n + a.n, 0);
    D.bySub = D.subtopics.map(() => []);
    D.order = D.areas.map((a, i) => i).sort((i, k) => D.areas[i].x - D.areas[k].x);
    D.tlinks = D.links || [];
    if (!D.total) { statusEl.textContent = "No papers yet."; return; }
    statusEl.hidden = true;
    setCount();
    renderList();
    resize();
    Object.assign(view, wholeMap());
    redraw();
    // The map is drawn once, in the right typeface: drawing first in a stand-in font and again
    // when Inter arrives made every name jump on each reload. Wait for Inter (briefly at most).
    const faces = ["400 12px Inter", "500 12px Inter", "600 12px Inter", "700 12px Inter"];
    const loaded = document.fonts && document.fonts.load ? Promise.all(faces.map((f) => document.fonts.load(f))) : Promise.resolve();
    Promise.race([loaded, new Promise((done) => setTimeout(done, 1500))]).catch(() => {}).then(() => { fontsReady = true; app.classList.add("ready"); resize(); redraw(); });
  }

  function addPapers(list) {
    if (!Array.isArray(list)) throw new Error("no papers");
    D.papers = list;
    D.bySub = D.subtopics.map(() => []);
    // a link joins a paper to each of its three closest relatives (drawn once per pair)
    const seen = new Set();
    D.edges = [];
    D.papers.forEach((p, i) => {
      for (const j of p.nb.slice(0, 3)) {
        const key = i < j ? i * 100000 + j : j * 100000 + i;
        if (!seen.has(key)) { seen.add(key); D.edges.push([i, j]); }
      }
      D.bySub[p.s].push(i);
      p.h = [p.t.toLowerCase(), p.au.join(" ").toLowerCase(), ""];   // the abstract is added when it arrives
    });
    setCount();
    if (qEl.value.trim()) search(); else renderList();   // topics open in the list get their papers
    // a link to one paper opens that paper
    const m = /^#p=(.+)$/.exec(location.hash);
    let i = -1;
    try { if (m) i = D.papers.findIndex((p) => p.id === decodeURIComponent(m[1])); } catch (err) { /* bad link */ }
    if (i >= 0) pin(i, true);
    redraw();
  }

  // On a phone the intro is one line at the top of the list panel; a tap opens it in full
  // and another closes it. (On a wide screen it is always shown in full: see style.css.)
  const about = document.querySelector(".side__about");
  about.addEventListener("click", () => about.classList.toggle("open"));
  window.addEventListener("resize", resize);
  if (window.ResizeObserver) new ResizeObserver(resize).observe(mapEl);
  resize();
  const build = document.querySelector('meta[name="build"]'), stamp = build ? "?v=" + build.content : "";
  // The abstracts are most of the data and the map does not need them to appear, so they
  // come in a second file once the map is showing. Until then a card has no abstract and
  // the search looks in titles and authors only.
  function addAbstracts() {
    fetch("abstracts.json" + stamp, { priority: "low" })
      .then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); })
      .then((list) => {
        if (!Array.isArray(list) || list.length !== D.papers.length) return;
        D.papers.forEach((p, i) => { p.ab = String(list[i] || ""); p.h[2] = p.ab.toLowerCase(); });
        if (qEl.value.trim()) search();
        if (pinned >= 0) fillCard(pinned, true);
      })
      .catch(() => {});   // the map works without them
  }
  const fail = (text) => { statusEl.textContent = text; statusEl.hidden = false; };
  const papers = fetch("data.json" + stamp)   // asked for at once; the page's preload has usually started it already
    .then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); });
  let core = null;
  try { core = JSON.parse(document.getElementById("core").textContent); } catch (err) { /* handled below */ }
  if (core && core.areas && core.subtopics) {
    start(core);
    papers.then((data) => { addPapers(data.papers); addAbstracts(); }).catch(() => fail("Could not load the papers."));
  } else fail("Could not load the map data.");
})();
