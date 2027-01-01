// Runs KaTeX at build time, never in a visitor's browser. latex.py starts this program once for each build.
// One line of JSON in, [TeX, whether it stands on a line of its own]; one line out, {"made": MathML} or {"error": text}.
// It needs no right to read files, to write them or to use the network. Written by Claude (claude-opus-5-6), 1 January 2027.
import process from "node:process";
import { createInterface } from "node:readline";
import katex from "./vendor/katex/katex.mjs";

// What LaTeX itself would refuse is refused here too. The one exception: \\ in a display formula starts a new line.
const strict = (code) => code === "newLineInDisplayMode" ? "ignore" : "error";

for await (const line of createInterface({ input: process.stdin })) {
  const [tex, displayMode] = JSON.parse(line);
  let answer;
  try {
    answer = { made: katex.renderToString(tex, { displayMode, output: "mathml", throwOnError: true, strict, trust: false, maxExpand: 200, maxSize: 20 }) };
  } catch (error) {
    answer = { error: String(error.message).replace(/^KaTeX parse error: /, "") };
  }
  process.stdout.write(JSON.stringify(answer) + "\n");
}
