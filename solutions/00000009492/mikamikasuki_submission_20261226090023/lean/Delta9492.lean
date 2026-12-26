import Mathlib.Combinatorics.Nullstellensatz

namespace Grid9492

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K] [DecidableEq K]

noncomputable def delta (S : σ → Finset K) (u : σ → K) : MvPolynomial σ K :=
  ∏ i : σ, ∏ b ∈ (S i).erase (u i), (X i - C b)

theorem eval_delta_ne_zero_iff_eq (S : σ → Finset K) (u x : σ → K)
    (hx : ∀ i, x i ∈ S i) :
    (delta S u).eval x ≠ 0 ↔ x = u := by
  classical
  have heval : (delta S u).eval x =
      ∏ i : σ, ∏ b ∈ (S i).erase (u i), (x i - b) := by
    simp [delta]
  constructor
  · intro hn
    by_contra hxu
    have hnot : ¬ ∀ i, x i = u i := by simpa only [funext_iff] using hxu
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hb : x i ∈ (S i).erase (u i) := by
      apply Finset.mem_erase.mpr
      exact ⟨hi, hx i⟩
    have hn' : (∏ i : σ, ∏ b ∈ (S i).erase (u i), (x i - b)) ≠ 0 := by
      rw [← heval]
      exact hn
    have hprod := (Finset.prod_ne_zero_iff.mp hn') i (Finset.mem_univ i)
    have hz := (Finset.prod_ne_zero_iff.mp hprod) (x i) hb
    exact hz (sub_self _)
  · intro hxu
    subst x
    rw [heval]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    have hbu : b ≠ u i := (Finset.mem_erase.mp hb).1
    exact sub_ne_zero.mpr hbu.symm

end Grid9492
