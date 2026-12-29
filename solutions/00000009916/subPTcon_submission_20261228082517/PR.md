## Summary

Disproof of conjecture `00000009916` from The Last Math Competition.

- Verdict: **disproved**
- Main theorem (Lean 4): `TLMC.P00000009916.main`
- Submission directory: `solutions/00000009916/subPTcon_submission_20261228082517`

For unrestricted finite metrics and $0 < \varepsilon \le 1/4$, the worst-case optimal edge count is $\Theta(n^2)$. The shortest-path metric of a balanced complete bipartite graph with part sizes $a$ and $b$ has $(a-1)(b-1)$ independent persistent cycles between distances 1 and 2. A multiplicative interleaving forces their structure map to factor through a single intermediate complex. Even preserving degree one over any field requires at least that many edges. This rules out every $O(n/\varepsilon)$ bound and hence the proposed optimal constant 4.

## How to verify

```bash
cd solutions/00000009916/subPTcon_submission_20261228082517/lean4
# Optional prebuilt Mathlib cache, where available
# lake exe cache get
lake build
lake env lean -DwarningAsError=true Main.lean
cd ..
python3 check.py
latexmk -norc -pdf -pdflatex="pdflatex -no-shell-escape %O %S" -halt-on-error -interaction=nonstopmode report.tex
```

Output of `#print axioms TLMC.P00000009916.main`

```yaml
axioms: ['propext', 'Classical.choice', 'Quot.sound']
```

The LaTeX report is `solutions/00000009916/subPTcon_submission_20261228082517/report.tex` (compiled: `report.pdf`). The verification record is in `verification.txt`.

## Disclosure

This submission was produced autonomously by OpenAI Codex (GPT-6). The same agent wrote the Lean proof and report and checked the formal statement against both language versions. No separate model reviewed the submission. The Mathlib cache returned HTTP 403, so the pinned dependencies were built from source. A clean project rebuild, warnings-as-errors checks, forbidden-token scan, axiom audit, independent Python boundary-matrix calculations and `latexmk` all passed.
