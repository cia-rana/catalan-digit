// Build docs/proof.pdf and docs/proof.ja.pdf from the Markdown sources.
//
//   cd tools && npm install && node build_pdf.mjs
//
// The Markdown is converted to HTML (math is rendered to MathML by KaTeX) and
// printed to PDF with a Chromium-based browser in headless mode. Set BROWSER
// to the browser executable if it is not found automatically. Set KEEP_HTML=1
// to keep the intermediate HTML files.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import katex from "katex";
import MarkdownIt from "markdown-it";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
// The git tag the links in the PDFs are pinned to; keep it in step with
// \repotag in paper/paper.tex.
const REPO_TAG = "v1.0.2";
const REPO = `https://github.com/cia-rana/catalan-digit/blob/${REPO_TAG}/`;
const DOCS = [
  { src: "docs/proof.md", lang: "en" },
  { src: "docs/proof.ja.md", lang: "ja" },
];

const CSS = `
@page { size: A4; margin: 20mm 18mm; }
body { font-family: "Times New Roman", "Yu Mincho", "Noto Serif CJK JP", serif;
       font-size: 11pt; line-height: 1.55; color: #000; }
h1 { font-size: 19pt; } h2 { font-size: 15pt; margin-top: 1.6em; border-bottom: 1px solid #999; }
h3 { font-size: 12pt; margin-top: 1.3em; }
h2, h3 { break-after: avoid; }
a { color: #0b4f9e; text-decoration: none; }
code { font-family: Consolas, "DejaVu Sans Mono", monospace; font-size: 9.5pt; }
blockquote { margin: 1em 0; padding: .2em 1em; border-left: 3px solid #666; background: #f5f5f5; }
table { border-collapse: collapse; margin: 1em 0; font-size: 10pt; }
th, td { border: 1px solid #999; padding: 3px 8px; }
.author { text-align: center; margin-bottom: 1.5em; } .author p { margin: .2em 0; }
h1:first-child { text-align: center; }
.abstract { margin: 0 2.5em 2em; font-size: 10pt; }
pre { font-size: 9pt; background: #f5f5f5; padding: .6em .8em; white-space: pre-wrap; }
.display { text-align: center; margin: .9em 0; break-inside: avoid; }
math { font-family: "Cambria Math", "STIX Two Math", "Latin Modern Math", math; }
`;

function tex(src, displayMode) {
  return katex.renderToString(src, { displayMode, output: "mathml", throwOnError: true });
}

// Replace math by placeholders so that Markdown never sees the rendered HTML.
function extractMath(md) {
  const store = [];
  const keep = (html) => `MATHX${store.push(html) - 1}X`;
  const out = [];
  const lines = md.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const open = lines[i].match(/^(\s*(?:>\s?)?\s*)```math\s*$/);
    if (open) {
      const prefix = open[1];
      const body = [];
      for (i++; !lines[i].trim().replace(/^>\s*/, "").startsWith("```"); i++) {
        body.push(lines[i].startsWith(prefix) ? lines[i].slice(prefix.length) : lines[i].replace(/^\s*>\s?/, ""));
      }
      out.push(`${prefix}<div class="display">${keep(tex(body.join("\n"), true))}</div>`);
      continue;
    }
    // inline math, outside code spans
    out.push(
      lines[i]
        .split(/(`[^`]*`)/)
        .map((part, k) => (k % 2 ? part : part.replace(/\$([^$\n]+)\$/g, (_, t) => keep(tex(t, false)))))
        .join(""),
    );
  }
  return { text: out.join("\n"), store };
}

function slug(text) {
  return text
    .replace(/<[^>]+>/g, "")
    .trim()
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s-]/gu, "")
    .replace(/\s/g, "-");
}

function render(file, lang) {
  const md = fs.readFileSync(path.join(ROOT, file), "utf8");
  const headings = [...md.matchAll(/^#{1,3} (.+)$/gm)].map((m) => m[1]);
  const { text, store } = extractMath(md);
  let html = new MarkdownIt({ html: true }).render(text);
  let h = 0;
  html = html.replace(/<h([1-3])>/g, (_, n) => `<h${n} id="${slug(headings[h++].replace(/\$/g, ""))}">`);
  html = html.replace(/MATHX(\d+)X/g, (_, n) => store[+n]);
  // links: other files of the repository -> GitHub
  const dir = path.posix.dirname(file);
  html = html.replace(/href="([^"#][^"]*)"/g, (m, url) =>
    /^[a-z]+:/.test(url) ? m : `href="${REPO}${path.posix.normalize(path.posix.join(dir, url))}"`,
  );
  const title = headings[0];
  return `<!DOCTYPE html><html lang="${lang}"><head><meta charset="utf-8"><title>${title}</title><style>${CSS}</style></head><body>${html}</body></html>`;
}

function findBrowser() {
  const candidates = [
    process.env.BROWSER,
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
    "/usr/bin/google-chrome",
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/mnt/c/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",
    "/mnt/c/Program Files/Google/Chrome/Application/chrome.exe",
  ];
  return candidates.find((p) => p && fs.existsSync(p));
}

const browser = findBrowser();
if (!browser) throw new Error("No Chromium-based browser found; set BROWSER.");
const wsl = browser.startsWith("/mnt/");
const native = (p) => (wsl ? execFileSync("wslpath", ["-w", p], { encoding: "utf8" }).trim() : p);
// On WSL the Windows browser cannot read the Linux temp directory reliably.
const tmpBase = wsl ? execFileSync("wslpath", [execFileSync("cmd.exe", ["/c", "echo %TEMP%"], { encoding: "utf8", cwd: "/mnt/c" }).trim()], { encoding: "utf8" }).trim() : os.tmpdir();
const tmp = fs.mkdtempSync(path.join(tmpBase, "catalan-digit-"));

for (const { src, lang } of DOCS) {
  const htmlPath = path.join(tmp, path.basename(src, ".md") + ".html");
  const pdfTmp = htmlPath.replace(/\.html$/, ".pdf");
  fs.writeFileSync(htmlPath, render(src, lang));
  execFileSync(
    browser,
    ["--headless=new", "--disable-gpu", "--no-pdf-header-footer", `--print-to-pdf=${native(pdfTmp)}`,
     (wsl ? "file:///" + native(htmlPath).replace(/\\/g, "/") : "file://" + htmlPath)],
    { stdio: "ignore", cwd: wsl ? "/mnt/c" : undefined },
  );
  const dest = path.join(ROOT, src.replace(/\.md$/, ".pdf"));
  fs.copyFileSync(pdfTmp, dest);
  console.log("wrote", path.relative(ROOT, dest));
}
if (process.env.KEEP_HTML) console.log("kept", tmp);
else fs.rmSync(tmp, { recursive: true, force: true });
