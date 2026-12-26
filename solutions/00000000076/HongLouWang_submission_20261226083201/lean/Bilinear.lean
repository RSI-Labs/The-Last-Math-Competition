import Mathlib

namespace TLMC.P00000000076

open Finset ComplexConjugate

private theorem splitIoc (f : ℕ → ℂ) (u : ℕ → ℕ) (hu : Monotone u)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc (u a) (u b), f i = ∑ k ∈ Ico a b, ∑ i ∈ Ioc (u k) (u (k+1)), f i := by
  let F (k : ℕ) := ∑ i ∈ Ioc 0 (u k), f i
  have hs (j k : ℕ) (h : j ≤ k) : ∑ i ∈ Ioc (u j) (u k), f i = F k - F j :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sum_Ioc_consecutive f (Nat.zero_le _) (hu h)))
  exact (hs _ _ hab).trans ((sum_Ico_sub F hab).symm.trans
    (sum_congr rfl fun k _ ↦ (hs k (k+1) (Nat.le_succ k)).symm))

private theorem boundSum {s : Finset ℕ} {f : ℕ → ℂ} {r : ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) * r := by
  simpa only [sum_const, nsmul_eq_mul] using (norm_sum_le_of_le s (n := fun _ ↦ r) h)

private theorem geoIoc {z : ℂ} {d : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ D) (a b : ℕ) :
    ‖∑ m ∈ Ioc a b, z^(d*m)‖ ≤ 2 * D := by
  have h0 (L : ℕ) : ‖∑ m ∈ Ioc 0 L, z^(d*m)‖ ≤ D := by
    rw [← Icc_succ_left_eq_Ioc]
    exact h L
  by_cases hab : a ≤ b
  · have e := sum_Ioc_consecutive (fun m ↦ z^(d*m)) (Nat.zero_le a) hab
    rw [show (∑ m ∈ Ioc a b, z^(d*m)) = _ from eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)]
    exact (norm_sub_le _ _).trans ((add_le_add (h0 b) (h0 a)).trans_eq (two_mul D).symm)
  · simp only [Ioc_eq_empty_of_le (le_of_not_ge hab), sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) hD

private theorem geoPair {z : ℂ} (hz : ‖z‖ = 1) {H : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ D)
    (a b n k : ℕ) (hkn : k < n) (hd : n - k ≤ H) :
    ‖∑ m ∈ Ioc a b, z^(m*n) * conj (z^(m*k))‖ ≤ 2 * D := by
  have hmul (m : ℕ) : z^(m*n) * conj (z^(m*k)) = z^((n-k)*m) := by
    have he : m*n = (n-k)*m + m*k := by
      rw [mul_comm (n-k), ← mul_add, Nat.sub_add_cancel hkn.le]
    rw [he, pow_add, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  simp_rw [hmul]
  exact geoIoc hD (geo (n-k) (by omega) hd) a b

private noncomputable def cutPhase (X : ℕ) (z : ℂ) (m n : ℕ) : ℂ :=
  if m ≤ X/n then z^(m*n) else 0

-- Restrict the common support of two columns to a single interval before using cancellation.
private theorem cutCorr {z : ℂ} (hz : ‖z‖ = 1) {H : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ D)
    (X a b c n k : ℕ) (hn : n ∈ Ioc c (c+H)) (hk : k ∈ Ioc c (c+H)) :
    ‖∑ m ∈ Ioc a b, cutPhase X z m n * conj (cutPhase X z m k)‖ ≤
      (if k = n then (b : ℝ) else 0) + 2 * D := by
  let s := Ioc a (min b (min (X/n) (X/k)))
  have e : (∑ m ∈ Ioc a b, cutPhase X z m n * conj (cutPhase X z m k)) =
      ∑ m ∈ s, z^(m*n) * conj (z^(m*k)) := by
    have es : s = {m ∈ Ioc a b | m ≤ X/n ∧ m ≤ X/k} := by
      ext m
      simp only [s, mem_Ioc, mem_filter, le_min_iff, and_assoc]
    rw [es, sum_filter]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases h : m ≤ X/n <;> by_cases h' : m ≤ X/k <;> simp [cutPhase, h, h']
  rw [e]
  obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
  obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
  by_cases h : k = n
  · rw [ite_eq_left h]
    have hs : (s.card : ℝ) ≤ b := by
      exact_mod_cast (show s.card ≤ b by unfold s; rw [Nat.card_Ioc]; omega)
    have hu (m : ℕ) (_ : m ∈ s) : ‖z^(m*n) * conj (z^(m*k))‖ ≤ 1 := by
      simp [norm_pow, hz]
    exact (boundSum hu).trans ((mul_one _).le.trans
      (hs.trans (le_add_of_nonneg_right (by positivity))))
  rw [ite_eq_right h, zero_add]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact geoPair hz hD geo a _ n k hlt (by omega)
  · rw [← Complex.norm_conj, map_sum]
    simp only [map_mul, starRingEnd_self_apply, mul_comm (conj _)]
    exact geoPair hz hD geo a _ k n hgt (by omega)

private theorem expandEnergy (s t : Finset ℕ) (B : ℕ → ℂ) (P : ℕ → ℕ → ℂ) :
    ((∑ m ∈ s, ‖∑ n ∈ t, B n * P m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ t, ∑ k ∈ t, (B n * conj (B k)) * (∑ m ∈ s, P m n * conj (P m k)) := by
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ by ring

-- Each row of the correlation matrix costs at most U² (b + 2HD), with HD ≤ b.
private theorem boundEnergy (X a b c H : ℕ) {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hHD : H * D ≤ (b : ℝ)) {z : ℂ} (hz : ‖z‖ = 1)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ D)
    (B : ℕ → ℂ) (hB : ∀ n, ‖B n‖ ≤ U) :
    ∑ m ∈ Ioc a b, ‖∑ n ∈ Ioc c (c+H), B n * cutPhase X z m n‖ ^ 2 ≤
      H * (U^2 * (4 * (b : ℝ))) := by
  let s := Ioc a b
  let t := Ioc c (c+H)
  let P := cutPhase X z
  have hc : t.card = H := by simp [t, Nat.card_Ioc]
  have hr (n : ℕ) (hn : n ∈ t) :
      ‖∑ k ∈ t, (B n * conj (B k)) * (∑ m ∈ s, P m n * conj (P m k))‖ ≤
        U^2 * (4 * (b : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ t, U^2 * ((if k = n then (b : ℝ) else 0) + 2 * D) := by
        refine norm_sum_le_of_le t fun k hk ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul (mul_le_mul (hB n) (hB k) (norm_nonneg _) hU)
          (cutCorr hz hD geo X a b c n k hn hk) (norm_nonneg _) (by positivity)
      _ = U^2 * (b + H * (2 * D) : ℝ) := by
        rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left hn, sum_const, hc, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) b]) (sq_nonneg _)
  have he := boundSum hr
  rw [← expandEnergy, Complex.norm_real, Real.norm_eq_abs, hc] at he
  exact (le_abs_self _).trans he

private theorem blockEstimate (X a b c H : ℕ) {U D W : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (hH : W^2 = H) (hHD : H * D ≤ (b : ℝ)) {z : ℂ} (hz : ‖z‖ = 1)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ D)
    (A B : ℕ → ℂ) (hA : ∀ m, ‖A m‖ ≤ U) (hB : ∀ n, ‖B n‖ ≤ U) :
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc c (c+H), A m * B n * cutPhase X z m n‖ ≤
      2 * b * W * U^2 := by
  let s := Ioc a b
  let F (m : ℕ) := ∑ n ∈ Ioc c (c+H), B n * cutPhase X z m n
  have h1 : ∑ m ∈ s, ‖A m‖^2 ≤ (b : ℝ) * U^2 := by
    have hc : (s.card : ℝ) ≤ b := by
      exact_mod_cast (show s.card ≤ b by unfold s; rw [Nat.card_Ioc]; omega)
    calc
      _ ≤ ∑ _m ∈ s, U^2 := sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA m) _
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have h2 : ∑ m ∈ s, ‖F m‖^2 ≤ H * (U^2 * (4 * (b : ℝ))) :=
    boundEnergy X a b c H hU hD hHD hz geo B hB
  have h3 : (∑ m ∈ s, ‖A m‖ * ‖F m‖)^2 ≤ (2 * (b : ℝ) * W * U^2)^2 := by
    calc
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq s (fun m ↦ ‖A m‖) (fun m ↦ ‖F m‖)
      _ ≤ b * U^2 * (H * (U^2 * (4 * (b : ℝ)))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [← hH]; ring
  conv_lhs => simp only [mul_assoc, ← mul_sum]
  exact (norm_sum_le_of_le s (n := fun m ↦ ‖A m‖ * ‖F m‖)
    (f := fun m ↦ A m * F m) fun m _ ↦ (norm_mul _ _).le).trans
      (le_of_sq_le_sq h3 (by positivity))

private theorem padRow (X m c L : ℕ) (hm : 0 < m) (hL : X/m ≤ L) (z : ℂ)
    (A B : ℕ → ℂ) :
    ∑ n ∈ Icc (c+1) (X/m), A m * B n * z^(m*n) =
      ∑ n ∈ Ioc c (c+L), A m * B n * cutPhase X z m n := by
  have hf (n : ℕ) (hn : c < n) : m ≤ X/n ↔ n ≤ X/m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < n), Nat.le_div_iff_mul_le hm, mul_comm]
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro n hn
    simp only [mem_Icc, mem_Ioc] at *
    omega
  · intro n hn
    simp only [mem_sdiff, mem_Ioc, mem_Icc] at hn
    simp [cutPhase, hf n hn.1.1, show ¬ n ≤ X/m by omega]
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    rw [cutPhase, ite_eq_left ((hf n hn₁).mpr hn₂)]

private theorem sumBlocks (s : Finset ℕ) (C H K : ℕ) (f : ℕ → ℕ → ℂ) {R : ℝ}
    (h : ∀ c : ℕ, ‖∑ m ∈ s, ∑ n ∈ Ioc c (c+H), f m n‖ ≤ R) :
    ‖∑ m ∈ s, ∑ n ∈ Ioc C (C + K*H), f m n‖ ≤ (K : ℝ) * R := by
  let u := fun k : ℕ ↦ C + k * H
  have hu : Monotone u := fun _ _ h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right H h) C
  have he (m : ℕ) := splitIoc (f m) u hu (Nat.zero_le K)
  have h0 : u 0 = C := by simp [u]
  have hs (i : ℕ) : u (i+1) = u i + H := by simp [u, add_mul, add_assoc]
  have hrow (m : ℕ) : ∑ n ∈ Ioc C (C + K*H), f m n =
      ∑ i ∈ Ico 0 K, ∑ n ∈ Ioc (u i) (u i + H), f m n := by
    simpa only [h0, hs] using he m
  simp_rw [hrow]
  rw [sum_comm]
  have hb := boundSum (s := Ico 0 K) (fun i _ ↦ h (u i))
  simpa only [Nat.card_Ico, Nat.sub_zero] using hb

private theorem stripEstimate (T X j : ℕ) (hT : 2 ≤ T) (hX : X ≤ T^1000) (hj : 100 ≤ j)
    (hj' : j ≤ 900) (z : ℂ) (hz : ‖z‖ = 1)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ T^48 → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ (T:ℝ)^52)
    (A B : ℕ → ℂ) (hA : ∀ m, ‖A m‖ ≤ (T:ℝ)^2) (hB : ∀ n, ‖B n‖ ≤ (T:ℝ)^2) :
    ‖∑ m ∈ Ioc (T^j) (T^(j+1)), ∑ n ∈ Icc (T^100+1) (X/m), A m * B n * z^(m*n)‖ ≤
      2 * (T:ℝ)^982 := by
  have h1 : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  -- Start the blocks at T^100; pad the final rows by zeros beyond X/m.
  let K := T^(952-j)
  have hn (m : ℕ) (hm : m ∈ Ioc (T^j) (T^(j+1))) : X/m ≤ K * T^48 := by
    refine Nat.div_le_of_le_mul (hX.trans ?_)
    calc
      T^1000 = T^j * (K * T^48) := by
        unfold K
        rw [← pow_add, ← pow_add, show j + (952-j+48) = 1000 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (mem_Ioc.mp hm).1.le
  have hd : ((T^48 : ℕ) : ℝ) * (T:ℝ)^52 ≤ ((T^(j+1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_add]
    exact pow_le_pow_right₀ h1 (by omega)
  have hw : ((T:ℝ)^24)^2 = ((T^48 : ℕ) : ℝ) := by
    rw [← pow_mul, Nat.cast_pow]
  have hb := sumBlocks (Ioc (T^j) (T^(j+1))) (T^100) (T^48) K
    (fun m n ↦ A m * B n * cutPhase X z m n) (fun c ↦
      blockEstimate X (T^j) (T^(j+1)) c (T^48) (sq_nonneg (T:ℝ)) (by positivity)
        (by positivity) hw hd hz geo A B hA hB)
  have hr : (K : ℝ) * (2 * ((T^(j+1) : ℕ) : ℝ) * (T:ℝ)^24 * ((T:ℝ)^2)^2) ≤
      2 * (T:ℝ)^982 := by
    unfold K
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    calc
      _ = 2 * ((T:ℝ)^(952-j) * (T:ℝ)^(j+1) * (T:ℝ)^24 * (T:ℝ)^(2*2)) := by
        simp only [mul_assoc]
        rw [mul_left_comm]
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by norm_num)
  refine le_trans (le_of_eq (congrArg Norm.norm (sum_congr rfl ?_))) (hb.trans hr)
  exact fun m hm ↦ padRow X m (T^100) (K * T^48)
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1) (hn m hm) z A B

/-- Type II estimate for the hyperbolic region with both variables above `T^100`. -/
theorem bilinear (T X : ℕ) (hT : 2 ≤ T) (hX : X ≤ T^1000) (z : ℂ) (hz : ‖z‖ = 1)
    (geo : ∀ d : ℕ, 1 ≤ d → d ≤ T^48 → ∀ L : ℕ, ‖∑ m ∈ Icc 1 L, z^(d*m)‖ ≤ (T:ℝ)^52)
    (A B : ℕ → ℂ) (hA : ∀ m, ‖A m‖ ≤ (T:ℝ)^2) (hB : ∀ n, ‖B n‖ ≤ (T:ℝ)^2) :
    ‖∑ m ∈ Icc (T^100+1) X, ∑ n ∈ Icc (T^100+1) (X/m), A m * B n * z^(m*n)‖ ≤
      10000 * (T:ℝ)^982 := by
  let F (m : ℕ) := ∑ n ∈ Icc (T^100+1) (X/m), A m * B n * z^(m*n)
  have hzF (m : ℕ) (hm : X/m ≤ T^100) : F m = 0 := by
    unfold F
    rw [Icc_eq_empty_of_lt (Nat.lt_succ_of_le hm), sum_empty]
  have he : ∑ m ∈ Icc (T^100+1) X, F m = ∑ m ∈ Ioc (T^100) (T^900), F m := by
    refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ ↦ rfl)
    · intro m hm hm'
      have hm0 := (mem_Icc.mp hm).1
      have hle : T^900 ≤ m := le_of_not_ge fun h ↦ hm' (mem_Ioc.mpr ⟨hm0, h⟩)
      apply hzF
      apply Nat.div_le_of_le_mul
      rw [show (1000 : ℕ) = 900 + 100 by decide, pow_add] at hX
      exact hX.trans (Nat.mul_le_mul_right _ hle)
    · intro m hm hm'
      have hm0 := (mem_Ioc.mp hm).1
      have hlt : X < m := lt_of_not_ge fun h ↦ hm' (mem_Icc.mpr ⟨hm0, h⟩)
      exact hzF m ((Nat.div_eq_of_lt hlt).le.trans (Nat.zero_le _))
  have hu : Monotone (fun j : ℕ ↦ T^j) := fun _ _ h ↦ pow_le_pow_right₀ (by omega : 1 ≤ T) h
  change ‖∑ m ∈ Icc (T^100+1) X, F m‖ ≤ _
  rw [he, splitIoc F _ hu (by decide : 100 ≤ 900)]
  have hb (j : ℕ) (hj : j ∈ Ico 100 900) :
      ‖∑ m ∈ Ioc (T^j) (T^(j+1)), F m‖ ≤ 2 * (T:ℝ)^982 :=
    stripEstimate T X j hT hX (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le z hz geo A B hA hB
  refine (boundSum hb).trans ?_
  rw [← mul_assoc, Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end TLMC.P00000000076
