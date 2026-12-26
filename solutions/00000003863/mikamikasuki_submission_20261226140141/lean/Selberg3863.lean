import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

open Complex

namespace Selberg3863

abbrev Params := ℂ × ℂ × ℂ

noncomputable def betaPart (p : Params) : ℂ := Complex.betaIntegral p.1 p.2.1

def betaDomain : Set Params := {p | 0 < p.1.re ∧ 0 < p.2.1.re}

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m heq
  have hRe : z.re = -(m : ℝ) := by
    simpa using congrArg Complex.re heq
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

theorem isOpen_betaDomain : IsOpen betaDomain := by
  have hα : IsOpen {p : Params | 0 < p.1.re} :=
    isOpen_Ioi.preimage (continuous_re.comp continuous_fst)
  have hβ : IsOpen {p : Params | 0 < p.2.1.re} :=
    isOpen_Ioi.preimage (continuous_re.comp (continuous_fst.comp continuous_snd))
  simpa [betaDomain, Set.ofPred_and] using hα.inter hβ

private theorem gammaFst_differentiableOn :
    DifferentiableOn ℂ (fun p : Params => Complex.Gamma p.1) betaDomain := by
  intro p hp
  have hGamma := Complex.differentiableAt_Gamma p.1 (not_neg_nat_of_re_pos hp.1)
  exact (hGamma.comp p differentiableAt_fst).differentiableWithinAt

private theorem gammaSnd_differentiableOn :
    DifferentiableOn ℂ (fun p : Params => Complex.Gamma p.2.1) betaDomain := by
  intro p hp
  have hβcoord : DifferentiableAt ℂ (fun q : Params => q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hGamma := Complex.differentiableAt_Gamma p.2.1 (not_neg_nat_of_re_pos hp.2)
  exact (hGamma.comp p hβcoord).differentiableWithinAt

private theorem gammaSum_differentiableOn :
    DifferentiableOn ℂ (fun p : Params => Complex.Gamma (p.1 + p.2.1)) betaDomain := by
  intro p hp
  have hβcoord : DifferentiableAt ℂ (fun q : Params => q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hsum : DifferentiableAt ℂ (fun q : Params => q.1 + q.2.1) p :=
    differentiableAt_fst.add hβcoord
  have hRe : 0 < (p.1 + p.2.1).re := by
    rw [Complex.add_re]
    exact add_pos hp.1 hp.2
  have hGamma := Complex.differentiableAt_Gamma (p.1 + p.2.1)
    (not_neg_nat_of_re_pos hRe)
  exact (hGamma.comp p hsum).differentiableWithinAt

private theorem gammaSum_ne_zero (p : Params) (hp : p ∈ betaDomain) :
    Complex.Gamma (p.1 + p.2.1) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  rw [Complex.add_re]
  exact add_pos hp.1 hp.2

private theorem gammaQuotient_differentiableOn :
    DifferentiableOn ℂ
      (fun p : Params => Complex.Gamma p.1 * Complex.Gamma p.2.1 *
        (Complex.Gamma (p.1 + p.2.1))⁻¹) betaDomain := by
  intro p hp
  have hα := (gammaFst_differentiableOn p hp).differentiableAt (isOpen_betaDomain.mem_nhds hp)
  have hβ := (gammaSnd_differentiableOn p hp).differentiableAt (isOpen_betaDomain.mem_nhds hp)
  have hsum := (gammaSum_differentiableOn p hp).differentiableAt (isOpen_betaDomain.mem_nhds hp)
  have hinv := hsum.inv (gammaSum_ne_zero p hp)
  exact ((hα.mul hβ).mul hinv).differentiableWithinAt

theorem betaIntegral_differentiableOn :
    DifferentiableOn ℂ betaPart betaDomain := by
  apply gammaQuotient_differentiableOn.congr
  intro p hp
  change Complex.betaIntegral p.1 p.2.1 = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div p.1 p.2.1 hp.1 hp.2, div_eq_mul_inv]

theorem betaIntegral_differentiableAt_negNat (n : ℕ) :
    DifferentiableAt ℂ betaPart (1, 1, -((n : ℂ) + 1)) := by
  apply betaIntegral_differentiableOn.differentiableAt
  exact isOpen_betaDomain.mem_nhds (by simp [betaDomain])

end Selberg3863

namespace Selberg3863
/-- Both the empty insertion and the insertion x in one variable are
regular on a common open neighborhood of each indicated point. -/
theorem counterexample (n : ℕ) :
    ∃ U : Set Params, IsOpen U ∧ (1, 1, -((n : ℂ) + 1)) ∈ U ∧
      DifferentiableOn ℂ betaPart U ∧
      DifferentiableOn ℂ (betaPart ∘ (fun p : Params => (p.1 + 1, p.2.1, p.2.2))) U := by
  refine ⟨betaDomain, isOpen_betaDomain, by simp [betaDomain],
    betaIntegral_differentiableOn, ?_⟩
  let shift : Params → Params := fun p => (p.1 + 1, p.2.1, p.2.2)
  have hd : Differentiable ℂ shift := by unfold shift; fun_prop
  have hm : Set.MapsTo shift betaDomain betaDomain := by
    intro p hp
    exact ⟨by change 0 < (p.1 + 1).re; rw [add_re, one_re]; exact add_pos hp.1 one_pos, hp.2⟩
  exact betaIntegral_differentiableOn.comp hd.differentiableOn hm
#print axioms counterexample
end Selberg3863
