import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Prime81
open Real
noncomputable def mainTerm (x : ℝ) := exp x / (x^2 * log x)

theorem growth {x d : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d) (hdx : d ≤ x) :
    exp d * mainTerm x ≤ 8 * mainTerm (x+d) := by
  have hl := Real.log_pos (show 1 < x by linarith)
  have hl' := Real.log_pos (show 1 < x+d by linarith)
  have hp : 0 < x := by linarith
  have hq : x+d ≤ x^2 := by nlinarith
  have hlog : log (x+d) ≤ 2 * log x := by
    have h := Real.log_le_log (show 0 < x+d by positivity) hq
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hs : (x+d)^2 ≤ 4*x^2 := by nlinarith [sq_nonneg (x-d)]
  have hb := mul_le_mul hs hlog hl'.le (by positivity)
  unfold mainTerm
  rw [Real.exp_add, ← mul_div_assoc, ← mul_div_assoc, mul_comm (exp d),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (exp x * exp d) * (4*x^2 * (2 * log x)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
end Prime81
#print axioms Prime81.growth

namespace Prime81
open Real
def OfOrder (f : ℝ → ℝ) : Prop :=
  ∃ a b X : ℝ, 0 < a ∧ 0 < b ∧
    ∀ x ≥ X, a * mainTerm x ≤ f x ∧ f x ≤ b * mainTerm x

theorem no_order (f : ℝ → ℝ)
    (plateaus : ∀ d m : ℕ, ∃ x : ℕ, m ≤ x ∧ d ≤ x ∧ 2 ≤ x ∧
        f (↑(x+d : ℕ)) = f (↑x)) : ¬ OfOrder f := by
  rintro ⟨a,b,X,ha,_,h⟩
  obtain ⟨d,hd⟩ := exists_nat_gt (8*b/a)
  obtain ⟨m,hm⟩ := exists_nat_gt X
  obtain ⟨x,hxm,hxd,h2,hflat⟩ := plateaus d m
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast h2
  have hX : X ≤ (x : ℝ) := hm.le.trans (by exact_mod_cast hxm)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hg := growth hx hd0 (by exact_mod_cast hxd)
  have ht := (h (x+d) (by linarith)).1
  rw [Nat.cast_add] at hflat
  rw [hflat] at ht
  have hs := ht.trans (h x hX).2
  have he : 8*b < a * exp d := by
    rw [mul_comm a, ← div_lt_iff₀ ha]
    exact hd.trans_le (by linarith [Real.add_one_le_exp (d : ℝ)])
  have hl := Real.log_pos (show 1 < (x : ℝ) by linarith)
  have hp : 0 < mainTerm x := by unfold mainTerm; positivity
  have h₁ := mul_lt_mul_of_pos_right he hp
  have h₂ := mul_le_mul_of_nonneg_left hg ha.le
  linarith
end Prime81
#print axioms Prime81.no_order
