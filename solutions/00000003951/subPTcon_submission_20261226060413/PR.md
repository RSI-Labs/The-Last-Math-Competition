# Disprove 00000003951 — the bramble class count is identically zero

Both statements subtract one from the minimum hitting-set size. In a
width-k decomposition one bag hits the entire bramble, so order k+1
would require at least k+2 vertices where k+1 suffice.

Root the decomposition and choose the deepest among the shallowest
bags meeting each member. Connectivity across tree cuts and pairwise
touching force this bag to meet all members. Hence even before imposing
minimality or taking isomorphism classes the collection is empty.
This disproves exponential growth and thus the conjunction. No separate
interpretation of the wheel clause is required.

## Verification

- Lean 4.19.0 with Std only. From lean4/ run
  `lake clean && lake build && lake env lean -DwarningAsError=true Main.lean`.
  Both checks passed. See verification.txt for the build and five axiom
  reports, each limited to propext, Classical.choice and Quot.sound.
- From this directory run
  `pdflatex -halt-on-error -interaction=nonstopmode -output-directory=/tmp report.tex`.
  The two-page PDF compiled successfully. Page two maps the Lean definitions
  and theorems to the mathematical statement.
- No computational search or auxiliary program is needed for the proof.
- Base metadata marks both solution flags false. The selected fork had
  no open PRs. The upstream solutions path was absent and none of the
  11 open upstream PRs touched this problem at the time of checking.

Only the personal submission directory is added.
