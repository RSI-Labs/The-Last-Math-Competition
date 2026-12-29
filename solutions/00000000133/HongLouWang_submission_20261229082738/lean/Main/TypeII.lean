import Mathlib

namespace TLMC.P00000000133
open Finset
open scoped ComplexConjugate

private lemma secondMoment (s t : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ s, ‖∑ n ∈ t, F m n‖ ^ 2 ≤
      ∑ n ∈ t, ∑ k ∈ t, ‖∑ m ∈ s, F m n * conj (F m k)‖ := by
  have he : (↑(∑ m ∈ s, ‖∑ n ∈ t, F m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ t, ∑ k ∈ t, ∑ m ∈ s, F m n * conj (F m k) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [← Complex.ofReal_re (∑ m ∈ s, ‖∑ n ∈ t, F m n‖ ^ 2), he]
  exact (Complex.re_le_norm _).trans (norm_sum_le_of_le t fun _ _ ↦ norm_sum_le _ _)

private lemma corrPos (T : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (l u n k : ℕ) (h : k < n) :
    ‖∑ m ∈ Ioc l u, z ^ (m*n) * conj (z ^ (m*k))‖ ≤ 8 * (T : ℝ) * ↑(n-k) := by
  have he (m : ℕ) : z ^ (m*n) * conj (z ^ (m*k)) = z ^ ((n-k)*m) := by
    rw [show m*n = (n-k)*m + m*k by
      rw [mul_comm (n-k), ← mul_add, Nat.sub_add_cancel h.le], pow_add, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  simp_rw [he]
  rw [← Ico_succ_succ_eq_Ioc, sum_Ico_eq_sum_range]
  simp_rw [mul_add, pow_add, ← mul_sum]
  rw [norm_mul, norm_pow, hz, one_pow, one_mul]
  exact hg _ (Nat.sub_pos_of_lt h) _

private lemma corr (T : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (l u U n k H : ℕ) (hu : u ≤ U) (hn : n-k ≤ H) (hk : k-n ≤ H) :
    ‖∑ m ∈ Ioc l u, z ^ (m*n) * conj (z ^ (m*k))‖ ≤
      (if n = k then (U : ℝ) else 0) + 8 * (T : ℝ) * H := by
  rcases lt_trichotomy k n with h|h|h
  · rw [ite_eq_right h.ne', zero_add]
    exact (corrPos T z hz hg l u n k h).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  · subst k
    rw [ite_eq_left rfl]
    calc
      _ ≤ ∑ _m ∈ Ioc l u, (1 : ℝ) :=
        norm_sum_le_of_le _ fun _ _ ↦ by simp [norm_pow, hz]
      _ ≤ (U : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans hu)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h.ne, zero_add, ← Complex.norm_conj, map_sum]
    simp_rw [map_mul, Complex.conj_conj, mul_comm (conj _)]
    exact (corrPos T z hz hg l u k n h).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))

-- Keep the product cutoff on each column; their intersection is still an interval.
private noncomputable def col (X : ℕ) (z : ℂ) (b : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if m ≤ X / n then b n * z ^ (m*n) else 0

private lemma colPair (X : ℕ) (z : ℂ) (b : ℕ → ℂ) (l u n k : ℕ) :
    ∑ m ∈ Ioc l u, col X z b m n * conj (col X z b m k) =
      b n * conj (b k) *
        ∑ m ∈ Ioc l (min u (min (X/n) (X/k))), z ^ (m*n) * conj (z ^ (m*k)) := by
  have hs : Ioc l (min u (min (X/n) (X/k))) =
      (Ioc l u).filter fun m ↦ m ≤ X/n ∧ m ≤ X/k := by
    ext m
    simp [le_min_iff, and_assoc]
  rw [hs, sum_filter, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  by_cases hn : m ≤ X/n <;> by_cases hk : m ≤ X/k <;>
    simp [col, hn, hk]
  ring

private lemma colMoment (T : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (X l u q H : ℕ) (b : ℕ → ℂ) (hb : ∀ n ∈ Ioc q (q+H), ‖b n‖ ≤ (T : ℝ)) :
    ∑ m ∈ Ioc l u, ‖∑ n ∈ Ioc q (q+H), col X z b m n‖ ^ 2 ≤
      (H : ℝ) * ((T : ℝ)^2 * (u + H * (8 * (T : ℝ) * H))) := by
  refine (secondMoment _ _ _).trans ?_
  have hc : #(Ioc q (q+H)) = H := by simp
  calc
    _ ≤ ∑ _n ∈ Ioc q (q+H), (T : ℝ)^2 * (u + H * (8 * (T : ℝ) * H)) := by
      refine sum_le_sum fun n hn ↦ ?_
      calc
        _ ≤ ∑ k ∈ Ioc q (q+H),
            (T : ℝ)^2 * ((if n = k then (u : ℝ) else 0) + 8 * (T : ℝ) * H) := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [colPair, norm_mul, norm_mul, Complex.norm_conj, sq]
          refine mul_le_mul (mul_le_mul (hb n hn) (hb k hk) (norm_nonneg _) (by positivity))
            (corr T z hz hg _ _ _ _ _ _ (min_le_left _ _) ?_ ?_)
            (norm_nonneg _) (by positivity) <;>
            simp only [mem_Ioc] at hn hk <;> omega
        _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left hn, sum_const, hc,
            nsmul_eq_mul]
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]

private lemma chunk (T : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (X l u q H : ℕ) (a b : ℕ → ℂ) (ha : ∀ m ∈ Ioc l u, ‖a m‖ ≤ (T : ℝ))
    (hb : ∀ n ∈ Ioc q (q+H), ‖b n‖ ≤ (T : ℝ)) :
    ‖∑ n ∈ Ioc q (q+H), ∑ m ∈ Ioc l u, a m * col X z b m n‖ ^ 2 ≤
      (u * (T : ℝ)^2) * (H * ((T : ℝ)^2 * (u + H * (8 * (T : ℝ) * H)))) := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  let F (m : ℕ) := ∑ n ∈ Ioc q (q+H), col X z b m n
  calc
    _ ≤ (∑ m ∈ Ioc l u, ‖a m‖ * ‖F m‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact norm_sum_le_of_le _ fun m _ ↦ (norm_mul (a m) (F m)).le
    _ ≤ _ := by
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine mul_le_mul ?_ (colMoment T z hz hg X l u q H b hb)
        (by positivity) (by positivity)
      refine (sum_le_card_nsmul _ _ ((T : ℝ)^2) fun m hm ↦
        pow_le_pow_left₀ (norm_nonneg _) (ha m hm) _).trans ?_
      rw [nsmul_eq_mul, Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _)

-- Sum a uniform bound along arbitrary increasing interval endpoints.
private lemma chain (p : ℕ → ℕ) (hp : Monotone p) (f : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (h : ∀ i < N, ‖∑ x ∈ Ioc (p i) (p (i+1)), f x‖ ≤ B) :
    ‖∑ x ∈ Ioc (p 0) (p N), f x‖ ≤ N * B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← sum_Ioc_consecutive f (hp (Nat.zero_le N)) (hp (Nat.le_succ N)),
      Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (h N (Nat.lt_succ_self _)))

private lemma rebox (X m Q N : ℕ) (z : ℂ) (a b : ℕ → ℂ) (hm : 0 < m)
    (hN : X / m ≤ N) :
    ∑ n ∈ Ioc Q (X/m), a m * b n * z ^ (m*n) =
      ∑ n ∈ Ioc Q N, a m * col X z b m n := by
  have he : Ioc Q (X/m) = (Ioc Q N).filter fun n ↦ m ≤ X/n := by
    ext n
    simp only [mem_Ioc, mem_filter]
    by_cases h : Q < n
    · have hn : 0 < n := Nat.zero_lt_of_lt h
      have hh : m ≤ X/n ↔ n ≤ X/m := by
        rw [Nat.le_div_iff_mul_le hn, Nat.le_div_iff_mul_le hm, mul_comm]
      rw [hh]
      omega
    · simp [h]
  rw [he, sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  simp [col, mul_ite, mul_assoc]

private lemma chunkBound (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (X l u q : ℕ) (hu : T^42 ≤ u) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Ioc l u, ‖a m‖ ≤ (T : ℝ))
    (hb : ∀ n ∈ Ioc q (q+T^20), ‖b n‖ ≤ (T : ℝ)) :
    ‖∑ n ∈ Ioc q (q+T^20), ∑ m ∈ Ioc l u, a m * col X z b m n‖ ≤
      2 * u * (T : ℝ)^12 := by
  have h8 : (8 : ℝ) ≤ T := by exact_mod_cast (show 8 ≤ T by omega)
  have he : (T : ℝ)^20 * (8 * T * (T : ℝ)^20) ≤ u := by
    calc
      _ = 8 * (T : ℝ)^41 := by ring
      _ ≤ (T : ℝ) * (T : ℝ)^41 := by gcongr
      _ = (T : ℝ)^42 := by ring
      _ ≤ _ := by exact_mod_cast hu
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (chunk T z hz hg X l u q (T^20) a b ha hb).trans ?_
  rw [Nat.cast_pow]
  calc
    _ ≤ (u * (T : ℝ)^2) * ((T : ℝ)^20 * ((T : ℝ)^2 * (u + (u : ℝ)))) := by gcongr
    _ ≤ _ := by rw [← sub_nonneg]; ring_nf; positivity

-- On a block of m's, use T^k chunks starting just above T^44. The final
-- endpoint is padded by T^44; all the terms beyond the hyperbola are zero.
private lemma blockBound (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Ioc (T^44) (T^200), ‖a m‖ ≤ (T : ℝ))
    (hb : ∀ m ∈ Ioc (T^44) (T^200), ‖b m‖ ≤ (T : ℝ))
    (j k : ℕ) (hj : 44 ≤ j) (hjk : j + k = 180) :
    ‖∑ m ∈ Ioc (T^j) (T^(j+1)), ∑ n ∈ Ioc (T^44) (T^200 / m),
        a m * b n * z ^ (m*n)‖ ≤ 2 * (T : ℝ)^193 := by
  have ht : 0 < T := by omega
  let p (i : ℕ) := T^44 + i * T^20
  have hp : Monotone p := fun _ _ h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have he : p (T^k) ≤ T^200 := by
    change T^44 + T^k * T^20 ≤ _
    rw [← pow_add]
    calc
      _ ≤ T^199 + T^199 := add_le_add (Nat.pow_le_pow_right ht (by omega))
        (Nat.pow_le_pow_right ht (by omega))
      _ = T^199 * 2 := (mul_two _).symm
      _ ≤ T^199 * T := Nat.mul_le_mul_left _ (by omega)
      _ = T^200 := (pow_succ T 199).symm
  have hdiv (m : ℕ) (hm : m ∈ Ioc (T^j) (T^(j+1))) : T^200 / m ≤ p (T^k) := by
    obtain ⟨hl, _⟩ := mem_Ioc.mp hm
    apply Nat.div_le_of_le_mul
    calc
      _ = T^j * (T^k * T^20) := by rw [← pow_add, ← pow_add, show j+(k+20)=200 by omega]
      _ ≤ _ := Nat.mul_le_mul hl.le (Nat.le_add_left _ _)
  let F (n : ℕ) := ∑ m ∈ Ioc (T^j) (T^(j+1)), a m * col (T^200) z b m n
  calc
    _ = ‖∑ n ∈ Ioc (p 0) (p (T^k)), F n‖ := by
      congr 1
      unfold F
      rw [sum_comm (s := Ioc (p 0) (p (T^k))), show p 0 = T^44 by simp [p]]
      exact sum_congr rfl fun m hm ↦ rebox _ _ _ _ _ _ _
        (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (hdiv m hm)
    _ ≤ (↑(T^k) : ℝ) * (2 * ↑(T^(j+1)) * (T : ℝ)^12) := by
      refine chain p hp F _ (T^k) fun i hi ↦ ?_
      have hi' : p (i+1) = p i + T^20 := by simp [p, add_mul, add_assoc]
      rw [hi']
      refine chunkBound T hT z hz hg _ _ _ _ (Nat.pow_le_pow_right ht (by omega)) a b ?_ ?_
      · exact fun m hm ↦ ha m (Ioc_subset_Ioc (Nat.pow_le_pow_right ht hj)
          (Nat.pow_le_pow_right ht (by omega)) hm)
      · rw [← hi']
        exact fun n hn ↦ hb n (Ioc_subset_Ioc (Nat.le_add_right _ _)
          ((hp hi).trans he) hn)
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_pow, ← show k + (j+1) + 12 = 193 by omega,
        pow_add, pow_add]
      ring

/-- Type II estimate with both variables above T^44 and product at most T^200. -/
theorem typeII (T : ℕ) (hT : 1000 ≤ T) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ d : ℕ, 0 < d → ∀ n : ℕ, ‖∑ i ∈ range n, z ^ (d*i)‖ ≤ 8 * (T : ℝ) * d)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Ioc (T^44) (T^200), ‖a m‖ ≤ (T : ℝ))
    (hb : ∀ m ∈ Ioc (T^44) (T^200), ‖b m‖ ≤ (T : ℝ)) :
    ‖∑ m ∈ Ioc (T^44) (T^200), ∑ n ∈ Ioc (T^44) (T^200 / m),
        a m * b n * z ^ (m*n)‖ ≤ (T : ℝ)^195 := by
  have ht : 0 < T := by omega
  let p (i : ℕ) := T^(44+i)
  have hp : Monotone p := fun _ _ h ↦ Nat.pow_le_pow_right ht (Nat.add_le_add_left h _)
  let F (m : ℕ) := ∑ n ∈ Ioc (T^44) (T^200 / m), a m * b n * z ^ (m*n)
  calc
    _ = ‖∑ m ∈ Ioc (p 0) (p 112), F m‖ := by
      congr 1
      change ∑ m ∈ Ioc (T^44) (T^200), F m = ∑ m ∈ Ioc (T^44) (T^156), F m
      symm
      refine sum_subset (Ioc_subset_Ioc_right (Nat.pow_le_pow_right ht (by decide))) ?_
      intro m hm hm'
      have hl : T^156 < m := lt_of_not_ge fun h ↦
        hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, h⟩)
      have he : T^200 / m ≤ T^44 := by
        apply Nat.div_le_of_le_mul
        rw [show T^200 = T^156 * T^44 from pow_add T 156 44]
        exact Nat.mul_le_mul_right _ hl.le
      simp [F, Ioc_eq_empty_of_le he]
    _ ≤ (↑(112 : ℕ) : ℝ) * (2 * (T : ℝ)^193) := by
      refine chain p hp F _ 112 fun i hi ↦ ?_
      exact blockBound T hT z hz hg a b ha hb (44+i) (136-i) (by omega) (by omega)
    _ ≤ _ := by
      have h : (1000 : ℝ) ≤ T := by exact_mod_cast hT
      have h2 : (↑(112 : ℕ) : ℝ) * 2 ≤ (T : ℝ)^2 := by
        exact (show (↑(112 : ℕ) : ℝ) * 2 ≤ 1000^2 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) h _)
      rw [← mul_assoc, show (T : ℝ)^195 = (T : ℝ)^2 * (T : ℝ)^193 from pow_add _ 2 193]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)

end TLMC.P00000000133
