module

public import TLMC.P00000000061.Analytic
import Mathlib.Data.Nat.Prime.Factorial

public section

namespace TLMC.P00000000061

/-- A translate of any finite set fits into the composite block following a factorial. -/
lemma gap (s : Finset ℤ) : ∃ n : ℤ, ∀ l : PrimeSpectrum, l.val - n ∉ s :=
  let R := s.sup Int.natAbs
  let M := 2 * R + 2
  let n : ℤ := (M.factorial : ℤ) + R + 2
  ⟨n, fun l hl ↦
    have hR : (l.val - n).natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hl
    have hfac := Nat.factorial_pos M
    have hpos : 0 < l.val := by omega
    have hmem : l.val = 0 ∨ ∃ p : ℕ, p.Prime ∧ (l.val = p ∨ l.val = -p) := l.property
    hmem.elim (fun h ↦ by omega) fun ⟨p, hp, he⟩ ↦
      let d := p - M.factorial
      have hd : 2 ≤ d := by omega
      have hdiv : d ∣ M.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hdvd : d ∣ p := (show M.factorial + d = p by omega) ▸ dvd_add hdiv (dvd_refl d)
      Nat.not_prime_of_dvd_of_lt hdvd hd (by omega) hp⟩

/-- A suitable translate samples only a small tail, without repeated indices. -/
lemma small_shift (w : ℤ → ℝ) (hw : Summable w) (hn : ∀ k, 0 ≤ w k)
    {c : ℝ} (hc : 0 < c) : ∃ n : ℤ, (∑' l : PrimeSpectrum, w (l.val - n)) < c :=
  let ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero w).eventually (gt_mem_nhds hc)).exists
  let ⟨n, hgap⟩ := gap s
  let i : PrimeSpectrum → {k : ℤ // k ∉ s} := fun l ↦ ⟨l.val - n, hgap l⟩
  have hi : Function.Injective i := fun _ _ h ↦
    Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
  ⟨n, lt_of_le_of_lt (tsum_comp_le_tsum_of_inj (hw.subtype (· ∉ s))
    (fun k ↦ hn k.val) hi) hs⟩

/-- There is no measurable prime spectral set on the unit torus. -/
theorem main : ¬ ∃ E : Set Torus, MeasurableSet E ∧
    IsOrthoBasis (fun l : PrimeSpectrum ↦ expLp E l.val) :=
  fun ⟨E, hE, hb⟩ ↦
    let ⟨hr, hparseval⟩ := parseval E hE hb
    let ⟨n, hn⟩ := small_shift (fun k ↦ ‖A E k‖ ^ 2) (hasSum_sq_A E hE).summable
      (fun _ ↦ sq_nonneg _) (pow_pos hr 2)
    (ne_of_lt hn) (hparseval n)

end TLMC.P00000000061

#print axioms TLMC.P00000000061.main
