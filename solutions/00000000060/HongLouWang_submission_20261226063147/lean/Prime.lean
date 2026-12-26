import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.PrimeCounting

/-! # Prime frequencies as a subsequence of symmetric Fourier cutoffs -/

open Filter MeasureTheory Topology

namespace TLMC.P00000000060

private theorem nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private noncomputable def freq (n : ℕ) : ℤ := Nat.nth Nat.Prime n

private theorem freq_strict : StrictMono freq :=
  fun _ _ h ↦ Int.ofNat_lt.mpr (nth_strict h)

/-- Zero extension along the prime frequencies preserves square summability. -/
private theorem sparse_mem {c : ℕ → ℂ} (hc : Summable (fun n ↦ ‖c n‖ ^ 2)) :
    Memℓp (Function.extend freq c 0) 2 :=
  memℓp_gen <| (freq_strict.injective.summable_iff (fun k hk ↦ by
    simp [Function.extend_apply' c (0 : ℤ → ℂ) k hk])).mp (by
      simpa only [Function.comp_def, freq_strict.injective.extend_apply, ENNReal.toReal_ofNat,
        Real.rpow_two] using hc)

/-- Pull an almost-everywhere assertion back on each unit interval of the line. -/
private theorem lift_ae {P : AddCircle (1 : ℝ) → Prop} (hP : ∀ᵐ x, P x) :
    ∀ᵐ x : ℝ, P x := by
  simpa only [iUnion_Ioc_intCast, Measure.restrict_univ] using
    (ae_restrict_iUnion_iff (μ := volume) (fun k : ℤ ↦ Set.Ioc (k : ℝ) (k + 1))
      (fun x : ℝ ↦ P x)).mpr (fun k ↦
        (AddCircle.measurePreserving_mk 1 k).quasiMeasurePreserving.ae hP)

private theorem freq_in_cutoff {m N : ℕ} :
    freq m ∈ Finset.Icc (-(freq N)) (freq N) ↔ m ∈ Finset.range (N + 1) := by
  simp only [Finset.mem_Icc, neg_nonpos.mpr (show 0 ≤ freq N from Int.natCast_nonneg _)
    |>.trans (show 0 ≤ freq m from Int.natCast_nonneg _), true_and, freq_strict.le_iff_le,
    Finset.mem_range, Nat.lt_succ_iff]

/-- At the cutoff equal to the N-th prime, exactly the terms indexed by 0 through N remain. -/
private theorem sparse_sum (c : ℕ → ℂ) (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      c n * Complex.exp (2 * Real.pi * Complex.I * (Nat.nth Nat.Prime n : ℂ) * x)) =
    ∑ k ∈ Finset.Icc (-(freq N)) (freq N),
      Function.extend freq c 0 k • AddCircle.fourier k (x : AddCircle (1 : ℝ)) :=
  Finset.sum_of_injOn freq freq_strict.injective.injOn
    (fun _ hm ↦ freq_in_cutoff.mpr hm)
    (fun k hk hout ↦ by
      simp [Function.extend_apply' (f := freq) c (0 : ℤ → ℂ) k (fun ⟨m, hm⟩ ↦
        hout ⟨m, freq_in_cutoff.mp (hm.symm ▸ hk), hm⟩)])
    (fun n _ ↦ by
      rw [freq_strict.injective.extend_apply, smul_eq_mul, AddCircle.fourier_coe_apply,
        Complex.ofReal_one, div_one, freq, Int.cast_natCast])

/-- The circle Carleson theorem for L² implies almost-everywhere convergence on the real line
of the trigonometric series supported on the primes, summed in increasing order. -/
theorem of_carleson
    (h : ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f 2 AddCircle.haarAddCircle →
      ∀ᵐ x, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        AddCircle.fourierCoeff f n • AddCircle.fourier n x) atTop (𝓝 (f x))) :
    ∀ c : ℕ → ℂ, Summable (fun n ↦ ‖c n‖ ^ 2) → ∀ᵐ (x : ℝ), ∃ z : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        c n * Complex.exp (2 * Real.pi * Complex.I * (Nat.nth Nat.Prime n : ℂ) * x))
        atTop (𝓝 z) :=
  fun c hc ↦
    let a : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨Function.extend freq c 0, sparse_mem hc⟩
    let f := (AddCircle.fourierBasis (T := 1)).repr.symm a
    have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff f k = Function.extend freq c 0 k :=
      fun k ↦ (AddCircle.fourierBasis_repr f k).symm.trans <|
        congrArg (fun b : lp (fun _ : ℤ ↦ ℂ) 2 ↦ b k)
          (AddCircle.fourierBasis.repr.apply_symm_apply a)
    (lift_ae (h f (Lp.memLp f))).mono fun x hx ↦
      ⟨f x, (tendsto_add_atTop_iff_nat 1).mp <|
        (hx.comp nth_strict.tendsto_atTop).congr fun N ↦ by
          simpa only [Function.comp_apply, hcoeff, freq] using (sparse_sum c x N).symm⟩

end TLMC.P00000000060
