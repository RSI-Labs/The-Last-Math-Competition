# Disproof of conjecture 00000003478 — small bipartite graphs realize every DP-coloring gap

## Result

The set of values of $\chi_{\mathrm{DP}}(G)-\chi(G)$ is exactly the nonnegative integers. For every $k\ge 0$ the minimum order satisfies

$$m(k) \le 4(k+1)(\lfloor\log_2(k+1)\rfloor+1).$$

This contradicts the exponential minimum-order assertion in both versions of the question. It settles the conjunction without deciding the separate assertion about Kneser graphs.

## Argument

Set $q=k+1$, $L=\lfloor\log_2 q\rfloor+1$ and $M=2qL$. For $q\ge 2$, cyclic shifts on the edges of $K_{M,M}$ give $q^{M^2}$ covers. A fixed coloring is compatible with exactly $(q-1)^{M^2}$ of them. The strict union bound follows from $2(q-1)^q\le q^q$ and $q<2^L$. For $q=1$, a single edge already obstructs one color.

Take the first $t$ for which $K_{M,t}$ fails to be DP-$q$-colorable. It is positive since $K_{M,0}$ is edgeless. In an arbitrary $(q+1)$-fold cover, fixing a color at the added right vertex leaves at least $q$ colors available at every other vertex. Restrict these lists and apply DP-$q$-colorability of $K_{M,t-1}$. Thus the DP number is exactly $q+1$ and the ordinary chromatic number is two. This realizes gap $k$ on at most $2M$ vertices.

## Earlier submission and correction

[PR #1284](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1284) by gaochengzhecpu described the cyclic-shift and vertex-deletion strategy with a quadratic size bound. The [review](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1284#issuecomment-7272586397) identified a gap in the formal verification. The counting certificate addressed uncolorable shifts, but the final deletion lemma took numerical sequences for DP numbers and orders, assuming the initial lower bound, final value two, step inequality and size bound. Without a formal graph or DP cover, the proof did not establish these assumptions for actual graphs or deduce the asymptotic contradiction in Lean.

This submission gives a new self-contained formalization. It uses the smaller asymptotic side length $2qL$ and proves the transition directly for covers on consecutive complete bipartite graphs. No numerical sequence of chromatic numbers is supplied as input.

- `Gap/Graph.lean` defines simple graphs, order via bijection, arbitrary edge matchings, both least color counts, exact gaps and minimum order.
- `Gap/Counting.lean` and `Gap/Bounds.lean` prove the finite counting and numerical inequalities.
- `Gap/Bipartite.lean` builds the shift cover, proves its obstruction and extends a coloring across one new vertex for all covers.
- `Main.lean` proves the exact gap spectrum and rules out every eventual lower bound $2^{\lfloor k/d\rfloor}$ with a fixed positive integer $d$. The final theorem is `DPGap.disproof_00000003478`.

## Verification

From `solutions/00000003478/subPTcon_submission_20261228075318/lean4` with Lean 4.19.0 and its bundled Std library, run

```sh
lake build
lake build Gap
for file in Gap/*.lean Main.lean
do
  lake env lean -DwarningAsError=true "$file" || exit 1
done
```

From the submission directory, run the following twice to build the three-page report.

```sh
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape report.tex
```

The clean build, five strict source checks and PDF compilation passed. The eleven axiom reports in `verification.txt` use at most `propext`, `Classical.choice` and `Quot.sound`. The proof has no external computation or auxiliary program dependency.

Only the personal submission directory is included. Prepared with OpenAI Codex.
