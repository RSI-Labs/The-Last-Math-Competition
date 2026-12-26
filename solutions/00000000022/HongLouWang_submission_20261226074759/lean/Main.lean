import Field
import Compare

/-! Fixed S₃ counterexamples to the class comparison in conjecture 00000000022. -/

namespace TLMC.P00000000022
open Real NumberField
noncomputable section

def L (F : Type) [Field F] [NumberField F] : ℝ := log ((discr F).natAbs : ℝ)

def openBand (r : ℝ) : Prop := r < 1/2
def closedBand (r : ℝ) : Prop := r ≤ 1/2

/-- The symmetric difference bound, stated as two inequalities to allow extended infima. -/
def ClassComparison (band : ℝ → Prop) : Prop :=
  ∃ K B : ℝ, 0 ≤ K ∧ ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (e : Gal(F/ℚ) ≃* S3), B ≤ L F →
    scale e {1} band ≤ scale e swaps band + ↑(K * log (L F)) ∧
    scale e swaps band ≤ scale e {1} band + ↑(K * log (L F))

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

lemma size_estimate {D : ℕ} (hn : (18 : ℝ) < n) (hl : n ≤ D)
    (hu : D ∣ (9 * rad n) ^ 6) :
    log (n : ℝ) ≤ log (D : ℝ) ∧ log (log (D : ℝ)) ≤ 6 * √(n : ℝ) := by
  have h18 : 18 < n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlo : log (n : ℝ) ≤ log (D : ℝ) := log_le_log hn0 (Nat.cast_le.mpr hl)
  have har := Nat.pos_of_ne_zero (rad_sq n).ne_zero
  have hpow : 9 * rad n ≤ n ^ (n + 2) := by
    rw [pow_succ, mul_comm (n ^ (n + 1)) n]
    exact Nat.mul_le_mul (by omega) (rad_upper (by omega))
  have hD : D ≤ (n ^ (n + 2)) ^ 6 :=
    (Nat.le_of_dvd (by positivity) hu).trans (Nat.pow_le_pow_left hpow 6)
  have hD' : (D : ℝ) ≤ ((n : ℝ) ^ (n + 2)) ^ 6 := by exact_mod_cast hD
  have hd0 := hn0.trans_le (Nat.cast_le.mpr hl)
  have hlog := log_le_log hd0 hD'
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  have hL : log (D : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : 6 * ((n : ℝ) + 2) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      _ ≤ 6 * ((n : ℝ) + 2) * log n := by linarith
      _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul h1 (log_le_self hn0.le)
        (log_pos (by linarith : 1 < (n : ℝ))).le (sq_nonneg _)
      _ = _ := by ring
  have hp := (log_pos (by linarith : 1 < (n : ℝ))).trans_le hlo
  have hb := log_le_log hp hL
  rw [log_pow] at hb
  push_cast at hb
  exact ⟨hlo, by linarith [log_sqrt hn0.le, log_le_self (sqrt_nonneg (n : ℝ))]⟩

/-- A finite witness of failure: the unit ratio is zero at n even though the other
class has been permanently inside the open band since T, with n > T + K log L. -/
theorem witnesses (K B : ℝ) (hK : 0 ≤ K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (e : Gal(F/ℚ) ≃* S3) (T : ℝ) (n : ℕ),
      B ≤ L F ∧ T ∈ tails e swaps openBand ∧ T + K * log (L F) < n ∧
      error e {1} n = 1 := by
  obtain ⟨T, ht, htail⟩ := tail_bound
  obtain ⟨m, hm⟩ := exists_nat_gt (max 18 (max (exp B) ((6 * K + T) ^ 2)))
  obtain ⟨p, hp, hmp, hmod⟩ := Nat.exists_prime_gt_modEq_one m (by decide : 3 ≠ 0)
  obtain ⟨hp18, hlarge⟩ := max_lt_iff.mp (hm.trans (Nat.cast_lt.mpr hmp))
  obtain ⟨hexp, hs⟩ := max_lt_iff.mp hlarge
  have hpn : 18 < p := by exact_mod_cast hp18
  have hp3 : 3 ≤ p := by omega
  have hmod' : p % 3 = 1 := hmod
  have hd : p ∣ rad p := rad_dvd hp le_rfl (by omega)
  have ha : 1 < rad p := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (rad_sq p).ne_zero) hd)
  obtain ⟨F, fF, nf, gal, e, x, z, hx, hz, hg⟩ := cubic_field _ (rad_sq p) ha
  have hl : p ≤ (discr F).natAbs := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero F)))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (ramified (rad_sq p) hp hd hx)))
  have hu := cubic_discr_dvd (degree_six e) _ _ _ hx hz hg
  obtain ⟨hlow, hhigh⟩ := size_estimate hp18 hl hu
  have hB : B ≤ L F := ((lt_log_iff_exp_lt (by linarith : 0 < (p : ℝ))).mpr hexp).le.trans hlow
  have hsep : T + K * log (L F) < p := by
    have hs' := lt_sqrt_of_sq_lt hs
    have hr : 1 < √(p : ℝ) := by linarith
    unfold L
    linarith [mul_le_mul_of_nonneg_left hhigh hK, mul_lt_mul_of_pos_right hs'
      (show 0 < √(p : ℝ) by linarith), mul_lt_mul_of_pos_left hr (show 0 < T by linarith),
      sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  refine ⟨F, fF, nf, gal, e, T, p, hB, ⟨ht, ?_⟩, hsep, ?_⟩
  · intro y hy
    have he : mainTerm swaps y = li y / 2 := by rw [mainTerm, swaps_card, size]; push_cast; ring
    rw [openBand, error, swaps_primes e hp3 hx hz hg, he]
    exact htail y hy
  · simp [error, no_unit e hx hz hg]

/-- The conclusion holds even with different boundary conventions on the two sides. -/
theorem counterfamily (K B : ℝ) (hK : 0 ≤ K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (e : Gal(F/ℚ) ≃* S3), B ≤ L F ∧
      scale e swaps openBand + ↑(K * log (L F)) < scale e {1} closedBand := by
  obtain ⟨F, fF, nf, gal, e, T, p, hB, ht, hsep, he⟩ := witnesses K B hK
  have h1 : scale e swaps openBand ≤ ↑T := sInf_le ⟨T, ht, rfl⟩
  have h2 : (↑(p : ℝ) : EReal) ≤ scale e {1} closedBand := by
    refine le_sInf fun _ ⟨s, hs, eq⟩ ↦ eq ▸ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h ↦ ?_)
    have hbad := hs.2 p h.le
    norm_num [closedBand, he] at hbad
  refine ⟨F, fF, nf, gal, e, hB, ?_⟩
  have hlt : (T : EReal) + ↑(K * log (L F)) < ↑(p : ℝ) := by
    rw [← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr hsep
  exact (add_le_add_left h1 _).trans_lt (hlt.trans_le h2)

lemma scale_mono (e : Gal(F/ℚ) ≃* S3) (C : Finset S3) :
    scale e C closedBand ≤ scale e C openBand := by
  refine le_sInf fun _ ⟨s, hs, eq⟩ ↦ sInf_le ⟨s, ⟨hs.1, ?_⟩, eq⟩
  exact fun y hy ↦ le_of_lt (hs.2 y hy)

/-- The same counterexamples in real numbers. The implication isolates the only use
of pointwise Chebotarev: to certify that the identity tail is nonempty. The finite
witness and the extended-infimum separation require no such hypothesis. -/
theorem real_witnesses (K B : ℝ) (hK : 0 ≤ K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (e : Gal(F/ℚ) ≃* S3) (T : ℝ) (n : ℕ), B ≤ L F ∧
      T ∈ tails e swaps openBand ∧ T + K * log (L F) < n ∧ error e {1} n = 1 ∧
      (Filter.Tendsto (error e {1}) Filter.atTop (nhds 0) →
        ∀ band : ℝ → Prop, (∀ r, openBand r → band r) → (∀ r, band r → closedBand r) →
          (tails e {1} band).Nonempty ∧ (tails e swaps band).Nonempty ∧
          K * log (L F) < |sInf (tails e {1} band) - sInf (tails e swaps band)|) := by
  obtain ⟨F, fF, nf, gal, e, T, n, hB, ht, hsep, he⟩ := witnesses K B hK
  refine ⟨F, fF, nf, gal, e, T, n, hB, ht, hsep, he, ?_⟩
  intro hc band hsmall hlarge
  have hi := tail_nonempty e (band := band) hsmall hc
  have hT : T ∈ tails e swaps band := ⟨ht.1, fun y hy ↦ hsmall _ (ht.2 y hy)⟩
  have hu : (n : ℝ) ≤ sInf (tails e {1} band) := by
    refine le_csInf hi fun s hs ↦ le_of_not_gt fun h ↦ ?_
    have hb := hlarge _ (hs.2 n h.le)
    norm_num [closedBand, he] at hb
  have hs : sInf (tails e swaps band) ≤ T := csInf_le ⟨2, fun _ h ↦ h.1.le⟩ hT
  exact ⟨hi, ⟨T, hT⟩, lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

/-- Refute the last conjunct on one fixed group and conjugacy class, for both bands. -/
theorem main : ¬ ClassComparison openBand ∧ ¬ ClassComparison closedBand := by
  constructor
  · rintro ⟨K, B, hK, h⟩
    obtain ⟨F, fF, nf, gal, e, hB, hlt⟩ := counterfamily K B hK
    exact hlt.not_ge ((scale_mono e {1}).trans (h F e hB).1)
  · rintro ⟨K, B, hK, h⟩
    obtain ⟨F, fF, nf, gal, e, hB, hlt⟩ := counterfamily K B hK
    exact hlt.not_ge ((h F e hB).1.trans (add_le_add_left (scale_mono e swaps) _))

end
end TLMC.P00000000022

#print axioms TLMC.P00000000022.main
