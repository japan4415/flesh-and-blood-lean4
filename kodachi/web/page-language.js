import { language, onLanguageChange, setDuelLanguage } from "./duel-language.js";
import { translate, updateText } from "./page-text.js";

// Capture only the original template, before the page module inserts cards or user data.
const bindings = [];
const walker = document.createTreeWalker(document.documentElement, NodeFilter.SHOW_TEXT);
while (walker.nextNode()) {
  const node = walker.currentNode;
  const original = node.data;
  const parent = node.parentElement;
  if (!/[ぁ-龥]/u.test(original) || parent.closest("script, style, textarea")) continue;
  if (parent.closest("#duel") && !parent.closest("#rematch")) continue;
  const label = original.trim();
  bindings.push(() => {
    if (node.isConnected) node.data = original.replace(label, () => translate(label));
  });
}
for (const attribute of ["aria-label", "placeholder"]) {
  for (const element of document.querySelectorAll(`[${attribute}]`)) {
    const source = element.getAttribute(attribute);
    bindings.push(() => element.setAttribute(attribute, translate(source)));
  }
}

const toggle = document.createElement("button");
toggle.type = "button";
toggle.id = "page-language";
toggle.addEventListener("click", () => setDuelLanguage(toggle.lang));
document.querySelector(".header-inner").append(toggle);

function refresh() {
  document.documentElement.lang = language;
  toggle.lang = language === "en" ? "ja" : "en";
  toggle.textContent = language === "en" ? "日本語" : "EN";
  toggle.setAttribute("aria-label", language === "en" ? "日本語に切り替える" : "Switch to English");
  for (const update of bindings) update();
  document.querySelectorAll("[data-ui-text]").forEach(updateText);
}
onLanguageChange(refresh);
refresh();
