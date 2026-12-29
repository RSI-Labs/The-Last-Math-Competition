module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

open Filter Finset Real
open scoped Topology

@[expose] public section

namespace TLMC.P00000000102

private lemma factor_pos {p : ℕ} (hp : Nat.Prime p) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
    (by exact_mod_cast hp.one_lt))

private noncomputable def zetaTerm (s : ℝ) : ℕ →* ℝ where
  toFun n := 1 / (n : ℝ) ^ s
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    one_div_mul_one_div]

private lemma harmonicEuler (N : ℕ) :
    log (↑(N + 1) : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ))⁻¹ := by
  have h : ∀ {p : ℕ}, Nat.Prime p → ‖zetaTerm 1 p‖ < 1 := by
    intro p hp
    change ‖1 / (p : ℝ) ^ (1 : ℝ)‖ < 1
    rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
    exact sub_pos.mp (factor_pos hp)
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := zetaTerm 1) h (N + 1)).2
  simp only [zetaTerm, MonoidHom.coe_mk, OneHom.coe_mk, Real.rpow_one] at hh
  let e : (Icc 1 N) ↪ (N + 1).smoothNumbers :=
    ⟨fun i ↦ ⟨i.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp i.property).2)⟩,
      fun i j hij ↦ Subtype.ext (congrArg (fun q : (N + 1).smoothNumbers ↦ q.val) hij)⟩
  refine (log_add_one_le_harmonic N).trans ?_
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← sum_attach]
  have hm := hh.summable.sum_le_tsum ((Icc 1 N).attach.map e) (fun _ _ ↦ by positivity)
  rw [sum_map, hh.tsum_eq] at hm
  simp only [one_div, Rat.cast_inv, Rat.cast_natCast, Nat.primesLE] at hm ⊢
  exact hm

private lemma zetaUpper (N : ℕ) {s : ℝ} (hs : 1 < s) :
    (∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ) ^ s)⁻¹) ≤ ∑' m : ℕ, 1 / (m : ℝ) ^ s := by
  have ht : Summable (zetaTerm s) := Real.summable_one_div_nat_rpow.mpr hs
  exact (EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers ht (N + 1)).le.trans
    (Summable.tsum_subtype_le (zetaTerm s) _ (fun m ↦ by change 0 ≤ 1 / (m : ℝ) ^ s; positivity) ht)

private lemma zetaNearOne : ∀ᶠ n : ℕ in atTop,
    (∑' m : ℕ, 1 / (m : ℝ) ^ (1 + (4 * log n)⁻¹)) ≤ 8 * log n := by
  have ht : Tendsto (fun n : ℕ ↦ 4 * log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hs : Tendsto (fun n : ℕ ↦ 1 + (4 * log n)⁻¹) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero.comp ht).const_add 1
    · exact (ht.eventually (eventually_gt_atTop 0)).mono fun _ hn ↦
        Set.mem_Ioi.mpr (lt_add_of_pos_right 1 (inv_pos.mpr hn))
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp hs).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), ht.eventually (eventually_gt_atTop 0)] with n hn hp
  simp only [Function.comp_apply, add_sub_cancel_left, inv_mul_eq_div] at hn
  linarith [(div_lt_iff₀ hp).mp hn]

private lemma half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  linarith

private lemma compareFactor {n p : ℕ} (hn : 1 < (n : ℝ)) (hp : p ∈ Nat.primesLE (n ^ 2)) :
    (1 - 1 / (p : ℝ))⁻¹ ≤ ((1 - 1 / (p : ℝ) ^ (1 + (4 * log n)⁻¹))⁻¹) ^ 4 := by
  have hn' := log_pos hn
  have pp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have ppos : 0 < (p : ℝ) := by linarith
  have hlog := log_le_log ppos (show (p : ℝ) ≤ (n : ℝ) ^ 2 by
    exact_mod_cast (Nat.mem_primesLE.mp hp).1)
  rw [log_pow] at hlog
  have he : (p : ℝ) ^ ((4 * log n)⁻¹) ≤ 2 := by
    rw [Real.rpow_def_of_pos ppos, ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2),
      ← div_eq_mul_inv]
    exact le_trans ((div_le_iff₀ (by positivity)).mpr (by norm_num at hlog; linarith)) half_log_two
  let x := (p : ℝ) ^ (1 + (4 * log n)⁻¹)
  have hx : 1 < x := Real.one_lt_rpow (by linarith) (by positivity)
  have hx' : x ≤ 2 * p := by
    dsimp [x]
    rw [Real.rpow_add ppos, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right he ppos.le
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ : 0 < x - 1 := by linarith
  have hpow := one_add_mul_le_pow (a := 1 / (x - 1))
    (by linarith [show 0 < 1 / (x - 1) by positivity]) 4
  norm_num only [Nat.cast_ofNat] at hpow
  have hfrac : 1 / ((p : ℝ) - 1) ≤ 4 / (x - 1) := by
    rw [div_le_div_iff₀ h₁ h₂]
    linarith
  calc
    _ = 1 + 1 / ((p : ℝ) - 1) := by field_simp; ring
    _ ≤ 1 + 4 * (1 / (x - 1)) := by rw [← mul_div_assoc, mul_one]; gcongr
    _ ≤ (1 + 1 / (x - 1)) ^ 4 := hpow
    _ = ((1 - 1 / x)⁻¹) ^ 4 := by congr 1; field_simp; ring

private lemma smallEuler : ∀ᶠ n : ℕ in atTop,
    (∏ p ∈ Nat.primesLE (n ^ 2), (1 - 1 / (p : ℝ))⁻¹) ≤ (8 * log n) ^ 4 := by
  filter_upwards [eventually_gt_atTop 1, zetaNearOne] with n hn hz
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  let s : ℝ := 1 + (4 * log n)⁻¹
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  have hprod := zetaUpper (n ^ 2) hs
  have hnnp : 0 ≤ (∏ p ∈ Nat.primesLE (n ^ 2), (1 - 1 / (p : ℝ) ^ s)⁻¹) := by
    refine prod_nonneg fun p hp ↦ inv_nonneg.mpr (sub_nonneg.mpr ?_)
    have hp' := Real.one_lt_rpow (show 1 < (p : ℝ) by
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith : 0 < s)
    exact (div_le_one (by linarith)).mpr hp'.le
  refine le_trans ?_ (pow_le_pow_left₀ hnnp (hprod.trans hz) 4)
  rw [← prod_pow]
  exact Finset.prod_le_prod₀ (fun _ hp ↦ (inv_pos.mpr (factor_pos (Nat.mem_primesLE.mp hp).2)).le)
    (fun _ hp ↦ compareFactor hn' hp)

private lemma tailEuler (N z : ℕ) :
    (∏ p ∈ Nat.primesLE z \ Nat.primesLE N, (1 - 1 / (p : ℝ))) * log (↑(z + 1) : ℝ) ≤
      ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ))⁻¹ := by
  let S := Nat.primesLE z
  let T := Nat.primesLE N
  let f (p : ℕ) := 1 - 1 / (p : ℝ)
  have hpos : 0 < ∏ p ∈ S \ T, f p :=
    prod_pos fun p hp ↦ factor_pos (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hsplit : (∏ p ∈ S \ T, (f p)⁻¹) * (∏ p ∈ S ∩ T, (f p)⁻¹) = ∏ p ∈ S, (f p)⁻¹ := by
    have h : S \ (S ∩ T) = S \ T := by ext; simp
    rw [← h]
    exact prod_sdiff inter_subset_left
  rw [prod_inv_distrib] at hsplit
  refine (mul_le_mul_of_nonneg_left (harmonicEuler z) hpos.le).trans ?_
  change (∏ p ∈ S \ T, f p) * (∏ p ∈ S, (f p)⁻¹) ≤ ∏ p ∈ T, (f p)⁻¹
  rw [← hsplit, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    (fun _ hp ↦ (inv_pos.mpr (factor_pos (Nat.mem_primesLE.mp (mem_inter.mp hp).2).2)).le)
    (fun _ hp _ ↦ (one_le_inv₀ (factor_pos (Nat.mem_primesLE.mp hp).2)).mpr
      (sub_le_self _ (by positivity)))

private lemma scaleEuler {n : ℕ} (hn : 2 ≤ n) :
    let z := 2 ^ (n / (Nat.log 2 n) ^ 3)
    (n : ℝ) ≤ 32 * log n ^ 3 * log (↑(z + 1 : ℕ) : ℝ) := by
  let d := Nat.log 2 n
  let k := n / d ^ 3
  let z := 2 ^ k
  have hd : 0 < d := Nat.log_pos (by decide) hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hl := log_pos hn'
  have hd' : (d : ℝ) ≤ 2 * log n := by
    have hpow : (2 : ℝ) ^ d ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h := log_le_log (by positivity) hpow
    rw [log_pow] at h
    linarith [mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α := ℝ) d)]
  have hz : 0 < z := by unfold z; positivity
  have hk : (k : ℝ) + 1 ≤ 4 * log (↑(z + 1) : ℝ) := by
    have h₁ := log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ ↑(z + 1) by exact_mod_cast (show 2 ≤ z + 1 by omega))
    have h₂ := log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
      (show (2 : ℝ) ^ k ≤ ↑(z + 1) by exact_mod_cast Nat.le_succ z)
    rw [log_pow] at h₂
    linarith [half_log_two, mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α := ℝ) k)]
  calc
    (n : ℝ) ≤ (d : ℝ) ^ 3 * (k + 1 : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ n (show 0 < d ^ 3 by positivity)).le
    _ ≤ (2 * log n) ^ 3 * (4 * log (↑(z + 1) : ℝ)) := by gcongr
    _ = 32 * log n ^ 3 * log (↑(z + 1) : ℝ) := by ring

/-- Bound the loss from removing all prime divisors up to `n²` from the Euler product. -/
theorem sieveEuler (M : ℕ) (hM : 0 < M) : ∀ᶠ n : ℕ in Filter.atTop,
    let z := 2 ^ (n / (Nat.log 2 n) ^ 3)
    ((∏ p ∈ (Nat.primesLE z \ Nat.primesLE (n ^ 2)), (1 - 1 / (p : ℝ))) * (n : ℝ)) ^ M ≤
      (n : ℝ) := by
  have hs := ((Real.isLittleO_pow_log_id_atTop (n := 7 * M)).const_mul_left
    ((131072 : ℝ) ^ M)).eventuallyLE
  filter_upwards [eventually_gt_atTop M, smallEuler, tendsto_natCast_atTop_atTop.eventually hs]
    with n hmn he hb
  have hn : 2 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt hM hmn)
  let z := 2 ^ (n / (Nat.log 2 n) ^ 3)
  let P := ∏ p ∈ Nat.primesLE z \ Nat.primesLE (n ^ 2), (1 - 1 / (p : ℝ))
  have hp : 0 ≤ P := prod_nonneg fun p h ↦
    (factor_pos (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2).le
  have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hbound : P * n ≤ 131072 * log n ^ 7 := by
    calc
      P * n ≤ P * (32 * log n ^ 3 * log (↑(z + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (scaleEuler hn) hp
      _ = 32 * log n ^ 3 * (P * log (↑(z + 1) : ℝ)) := by ring
      _ ≤ 32 * log n ^ 3 * (8 * log n) ^ 4 :=
        mul_le_mul_of_nonneg_left ((tailEuler (n ^ 2) z).trans he) (by positivity)
      _ = 131072 * log n ^ 7 := by ring
  refine (pow_le_pow_left₀ (mul_nonneg hp (Nat.cast_nonneg _)) hbound M).trans ?_
  rw [mul_pow, ← pow_mul]
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (131072 : ℝ) ^ M * log n ^ (7 * M)),
    id_eq, Real.norm_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hb

end TLMC.P00000000102
