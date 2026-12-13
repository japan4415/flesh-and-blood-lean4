// Older Workers return only the compatibility flag. Never render arbitrary server text.
export function replayNotice({ compatible, mismatch }) {
  if (compatible === true) return "";
  switch (mismatch) {
    case "model": return "対戦時とモデルの版が異なります。";
    case "engine": return "対戦時とエンジンの版が異なります。";
    case "model-engine": return "対戦時とモデル・エンジンの両方の版が異なります。";
    case "release": return "版の表記は同じですが、配信内容が異なります。";
    case "unavailable": return "現在の配信設定を確認できません。";
    default: return "対戦時と現在の版の互換性を確認できません。";
  }
}

// Each sample precedes a human decision. Never interpolate across missing reviews.
export function reviewTimeline({ frames, compatible }) {
  const values = frames.map(({ review }) => compatible === true && Number.isFinite(review?.value) &&
    Math.abs(review.value) <= 1 ? review.value : null);
  const changes = [];
  for (let i = 1; i < values.length; i++) {
    if (values[i] == null || values[i - 1] == null) continue;
    const delta = values[i] - values[i - 1];
    if (Math.abs(delta) >= .001) changes.push({ i, delta });
  }
  changes.sort((a, b) => Math.abs(b.delta) - Math.abs(a.delta));
  return { values, changes: changes.slice(0, 3) };
}

export function comparisons({ action, review, board }) {
  const policy = review?.policy;
  if (!Array.isArray(policy) || policy.length !== board.actions.length ||
      policy.some(p => !Number.isFinite(p) || p < 0 || p > 1)) return [];
  const alternatives = policy.map((p, j) => ({ p, j })).filter(row => row.j !== action);
  return [{ p: policy[action], j: action }, ...alternatives.sort((a, b) => b.p - a.p).slice(0, 3)];
}

export function drawTimeline(svg, values) {
  const n = values.length;
  svg.setAttribute("viewBox", `0 0 ${Math.max(n, 1)} 100`);
  svg.replaceChildren();
  function path(d, color, width) {
    const line = document.createElementNS(svg.namespaceURI, "path");
    line.setAttribute("d", d);
    line.setAttribute("stroke", color);
    line.setAttribute("stroke-width", width);
    line.setAttribute("vector-effect", "non-scaling-stroke");
    svg.append(line);
  }
  path(`M0 50H${n}`, "#536763", 1);
  let curve = "", missing = "";
  values.forEach((value, i) => {
    if (value == null) missing += `M${i} 42V58`;
    else {
      const y = 50 - value * 45;
      curve += (values[i - 1] == null ? "M" : "L") + i + " " + y + "v0";
    }
  });
  if (missing) path(missing, "#a8afb3", 3);
  if (curve) path(curve, "#74dfcc", 2.5);
}

// Compare the same local calendar date that is displayed in the history.
export function filterGames(items, filters, catalog) {
  const query = filters.hero.trim().toLowerCase();
  return items.filter(item => {
    const date = new Date(item.uploaded);
    const day = [date.getFullYear(), date.getMonth() + 1, date.getDate()]
      .map(part => String(part).padStart(2, "0")).join("-");
    const heroes = [item.hero, item.opponent].filter(Boolean)
      .map(id => [id, catalog[id]?.name].join(" ").toLowerCase());
    return (!query || heroes.some(hero => hero.includes(query))) &&
      (!filters.outcome || (item.outcome ?? "unknown") === filters.outcome) &&
      (!filters.from || day >= filters.from) && (!filters.until || day <= filters.until) &&
      (!filters.minTurns || item.turns >= Number(filters.minTurns)) &&
      (!filters.maxTurns || item.turns <= Number(filters.maxTurns));
  }).sort((a, b) => Date.parse(b.uploaded) - Date.parse(a.uploaded));
}
