/-
Conjecture 00000000029 (The Last Math Competition).

The conjecture is **true**.  The main theorem is `TLMC.P00000000029.main`:

    theorem main : ∃ L : ℝ, L < 3 ∧
      Tendsto (fun n : ℕ => ((cap n : ℝ)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L)

where `cap n` is the maximal size of a subset of `F₃ⁿ = (Fin n → ZMod 3)` containing no
three-term arithmetic progression.  In words: the limit `lim_n cap (F₃ⁿ) ^ (1 / n)` exists
and is strictly smaller than `3`.

Modules:
* `TLMC.P00000000029.Cap` – cap sets, equivalent formulations, supermultiplicativity.
* `TLMC.P00000000029.EG`  – the Ellenberg–Gijswijt bound and its exponential form.
* `TLMC.P00000000029.Main` – Fekete's lemma and the main theorem.
-/
import TLMC.P00000000029.Cap
import TLMC.P00000000029.EG
import TLMC.P00000000029.Main

-- The main theorem, fully qualified:
#check @TLMC.P00000000029.main

-- Its logical foundations (must be exactly `propext`, `Classical.choice`, `Quot.sound`):

#print axioms TLMC.P00000000029.main
