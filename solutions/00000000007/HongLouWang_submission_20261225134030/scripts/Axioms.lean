/-
Axiom check for the Lean proof of conjecture 00000000007.

Run from the `lean/` directory:   lake env lean ../scripts/Axioms.lean
Expected output: every theorem depends only on
[propext, Classical.choice, Quot.sound].
-/
import TLMC.P00000000007

#print axioms TLMC.P00000000007.main
#print axioms TLMC.P00000000007.main_real
#print axioms TLMC.P00000000007.main_int
#print axioms TLMC.P00000000007.infinite_automatic_contains_geometric_tail
#print axioms TLMC.P00000000007.repunits_isAutomatic
#print axioms TLMC.P00000000007.repunits_sparse
