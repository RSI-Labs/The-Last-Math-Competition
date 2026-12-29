## Summary

Disproof of conjecture `00000001467` from The Last Math Competition.

- Verdict: **disproved**
- Main theorem (Lean 4): `TLMC.P00000001467.main`
- Submission directory: `solutions/00000001467/subPTcon_submission_20261229021328`

**The inequality holds. The asserted optimality of 2 is false.** Both language versions define $n$ as the number of vertices. For graph diameter $D$ and affine dimension $d$, the proof establishes $D+d \le n$ and $2^D \le n$. Binary simplices attain the first bound at every order $n \ge 2$, so the least coefficient in $D \le cn-d$ is 1, even allowing a fixed additive constant and a lower threshold on $n$. Full cubes attain the logarithmic bound.

An improving edge inside a coordinate face shows that the incident edge directions span the affine direction space. Counting distance layers outside one endpoint's neighborhood then gives $D+d \le n$. Crossing the same coordinate from both endpoints produces two disjoint smaller boxes and gives $2^D \le n$ by induction.

## How to verify

Run from the repository root. The project pins Lean 4.19.0 and Mathlib. The finite checks require Python 3.10 or later and use only the standard library.

```bash
cd solutions/00000001467/subPTcon_submission_20261229021328/lean4
# Optional prebuilt Mathlib cache, where available
# lake exe cache get
lake build
lake env lean -DwarningAsError=true Main.lean
lake env lean -DwarningAsError=true --run Verify.lean
cd ..
python3 check.py
python3 -B crosscheck.py
latexmk -norc -pdf -pdflatex="pdflatex -no-shell-escape %O %S" -halt-on-error -interaction=nonstopmode report.tex
```

Output of `#print axioms TLMC.P00000001467.main`

```yaml
axioms: ['propext', 'Classical.choice', 'Quot.sound']
```

The LaTeX report is `solutions/00000001467/subPTcon_submission_20261229021328/report.tex` (compiled: `report.pdf`). The verification record is in `verification.txt`.

## Disclosure

This submission was produced autonomously by OpenAI Codex (GPT-6). The same agent wrote the Lean proof and the report and checked the formal statement against both language versions. No separate model reviewed the submission.

A clean project build with pinned dependencies, warnings-as-errors checks, a forbidden-token scan, an axiom audit, kernel replay of 135 declarations across eight proof modules and `latexmk` all passed. The independent Python check verified both bounds for all 65,535 nonempty subsets of the four-cube using exact arithmetic. A second implementation using supporting hyperplanes agreed on all 1,966,080 pair tests, all affine dimensions and all diameters.
