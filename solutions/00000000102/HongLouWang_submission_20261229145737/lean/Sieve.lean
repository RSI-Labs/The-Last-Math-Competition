module

public import SieveEuler
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Filter
namespace TLMC.P00000000102
namespace Brun

noncomputable section

def count (X : ℕ) (s P : Finset ℕ) (m r : ℕ) : ℝ :=
  ((range X).filter fun a ↦ a ≡ r [MOD m] ∧ ∀ p ∈ P, ∀ i ∈ s, ¬p ∣ a + i).card

variable {X m p z k n : ℕ} {s P : Finset ℕ}

lemma count_empty (X : ℕ) (s : Finset ℕ) (hm : 0 < m) (r : ℕ) :
    |count X s ∅ m r - X / (m : ℝ)| ≤ 1 := by
  have hu : (X : ℝ) / m ≤ (↑(X / m) : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (X / m))).le
  have hl : (↑(X / m) : ℝ) ≤ (X : ℝ) / m := Nat.cast_div_le
  simp only [count, notMem_empty, false_implies, implies_true, and_true]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card X hm, abs_le]
  split <;> push_cast <;> constructor <;> linarith

lemma crt (h : m.Coprime p) {i : ℕ} (hi : i < p) (r a : ℕ) :
    a ≡ (Nat.chineseRemainder h r (p - i)).val [MOD m * p] ↔
      a ≡ r [MOD m] ∧ p ∣ a + i := by
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder h r (p - i)
  have hb0 : b + i ≡ 0 [MOD p] := by
    apply (hb'.add_right i).trans
    rw [Nat.sub_add_cancel hi.le, Nat.modEq_zero_iff_dvd]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨u, v⟩ ↦ ⟨u.trans hb, (v.add_right i).trans hb0⟩,
    fun ⟨u, v⟩ ↦ ⟨u.trans hb.symm,
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) (v.trans hb0.symm)⟩⟩

lemma count_insert (X : ℕ) (P : Finset ℕ) (h : m.Coprime p)
    (hs : ∀ i ∈ s, i < p) (r : ℕ) :
    count X s (insert p P) m r = count X s P m r -
      ∑ i ∈ s, count X s P (m * p) (Nat.chineseRemainder h r (p - i)).val := by
  simp only [count, ← sum_boole]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [forall_mem_insert]
  by_cases ha : a ≡ r [MOD m] ∧ ∀ q ∈ P, ∀ i ∈ s, ¬q ∣ a + i
  · by_cases hp : ∀ i ∈ s, ¬p ∣ a + i
    · rw [ite_eq_left ⟨ha.1, hp, ha.2⟩, ite_eq_left ha, sum_eq_zero, sub_zero]
      exact fun i hi ↦ ite_eq_right fun h' ↦ hp i hi ((crt h (hs i hi) r a).mp h'.1).2
    · rw [ite_eq_right (fun h' ↦ hp h'.2.1), ite_eq_left ha]
      push Not at hp
      obtain ⟨i, hi, hd⟩ := hp
      rw [sum_eq_single_of_mem i hi, ite_eq_left ⟨(crt h (hs i hi) r a).mpr ⟨ha.1, hd⟩, ha.2⟩,
        sub_self]
      intro j hj hne
      apply ite_eq_right
      intro H
      have hjd := ((crt h (hs j hj) r a).mp H.1).2
      have heq := (Nat.modEq_zero_iff_dvd.mpr hjd).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) heq).eq_of_lt_of_lt
        (hs j hj) (hs i hi))
  · rw [ite_eq_right (fun h' ↦ ha ⟨h'.1, h'.2.2⟩), ite_eq_right ha, sum_eq_zero, sub_zero]
    exact fun i hi ↦ ite_eq_right fun h' ↦ ha ⟨((crt h (hs i hi) r a).mp h'.1).1, h'.2⟩

def density (k : ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - k / (p : ℝ))

def amp (k : ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + 2 * k / (p : ℝ))

lemma amp_ge (k : ℕ) (P : Finset ℕ) : 1 ≤ amp k P :=
  one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)

lemma val_nonneg {p k : ℕ} (hp : p.Prime) (hk : k ≤ p) : 0 ≤ 1 - k / (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [sub_nonneg, div_le_iff₀ hp', one_mul]
  exact_mod_cast hk

lemma base (X : ℕ) (s : Finset ℕ) (hm : 0 < m) (r : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ k ≤ p) :
    |count X s P m r - X / (m : ℝ) * density k P| ≤ amp k P * (X / (m : ℝ) + 1) := by
  have hl : 0 ≤ density k P := prod_nonneg fun p hp ↦ val_nonneg (hP p hp).1 (hP p hp).2
  have hu : density k P ≤ 1 := prod_le_one₀ (fun p hp ↦ val_nonneg (hP p hp).1 (hP p hp).2)
    (fun _ _ ↦ sub_le_self _ (by positivity))
  have hc : count X s P m r ≤ count X s ∅ m r := by
    unfold count
    apply Nat.cast_le.mpr (card_le_card _)
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1, by simp⟩
  have hc' : 0 ≤ count X s P m r := Nat.cast_nonneg _
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (amp_ge k P))
  have hx : (0 : ℝ) ≤ X / (m : ℝ) := by positivity
  rw [abs_le]
  constructor
  · linarith [mul_le_of_le_one_right hx hu]
  · linarith [(abs_le.mp (count_empty X s hm r)).2, mul_nonneg hx hl]

lemma step {x a c d K p z : ℝ} (t : ℕ) (f : ℕ → ℝ) (hK : (s.card : ℝ) = K)
    (ha : 0 ≤ a) (hp : 0 < p) (hz : p ≤ z)
    (hc : |c - x * d| ≤ a * (x + z ^ (t+1)) / 2 ^ (t+1))
    (hf : ∀ i ∈ s, |f i - x / p * d| ≤ a * (x / p + z ^ t) / 2 ^ t) :
    |c - (∑ i ∈ s, f i) - x * ((1 - K / p) * d)| ≤
      (1 + 2 * K / p) * a * (x + z ^ (t+1)) / 2 ^ (t+1) := by
  have hz' : 0 < z := hp.trans_le hz
  have he : c - (∑ i ∈ s, f i) - x * ((1 - K / p) * d) =
      (c - x * d) - ∑ i ∈ s, (f i - x / p * d) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hK]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add hc ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ hf))).trans ?_)
  rw [nsmul_eq_mul, hK]
  have hk : 0 ≤ K := hK ▸ Nat.cast_nonneg _
  have hzt : z ^ t ≤ z ^ (t+1) / p := by
    rw [le_div_iff₀ hp, pow_succ]
    gcongr
  calc
    _ ≤ a * (x + z ^ (t+1)) / 2 ^ (t+1) + K * (a * (x / p + z ^ (t+1) / p) / 2 ^ t) := by
      gcongr
    _ = _ := by rw [pow_succ (2 : ℝ)]; ring

/-- Truncated inclusion-exclusion with an error estimate inside every progression. -/
lemma estimate (X : ℕ) (hs : s.card = k) (hz : 2 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ k ≤ p ∧ p ≤ z ∧ ∀ i ∈ s, i < p)
    (hm : 0 < m) (hco : ∀ p ∈ P, m.Coprime p) (r t : ℕ) :
    |count X s P m r - X / (m : ℝ) * density k P| ≤
      amp k P * (X / (m : ℝ) + (z : ℝ) ^ t) / 2 ^ t := by
  induction P using Finset.induction_on generalizing m r t with
  | empty =>
    simp only [density, amp, prod_empty, mul_one, one_mul]
    refine (count_empty X s hm r).trans ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast hz) t)
  | @insert p P hp ih =>
    obtain ⟨hp', _, hpz, hsp⟩ := hP p (mem_insert_self _ _)
    have hP' := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have hco' := fun q hq ↦ hco q (mem_insert_of_mem hq)
    have hc := hco p (mem_insert_self _ _)
    cases t with
    | zero =>
      rw [pow_zero, pow_zero, div_one]
      exact base X s hm r (fun q hq ↦ ⟨(hP q hq).1, (hP q hq).2.1⟩)
    | succ t =>
      have hc' : ∀ q ∈ P, (m * p).Coprime q := by
        intro q hq
        exact (hco' q hq).mul_left ((Nat.coprime_primes hp' (hP' q hq).1).mpr
          (fun he ↦ hp (he ▸ hq)))
      rw [count_insert X P hc hsp r, show density k (insert p P) =
          (1 - k / (p : ℝ)) * density k P from prod_insert hp,
        show amp k (insert p P) = (1 + 2 * k / (p : ℝ)) * amp k P from prod_insert hp]
      refine step (s := s) t _ (by exact_mod_cast hs) (zero_le_one.trans (amp_ge _ _))
        (by exact_mod_cast hp'.pos) (by exact_mod_cast hpz) (ih hP' hm hco' r (t+1)) ?_
      intro i _
      simpa only [Nat.cast_mul, div_mul_eq_div_div] using ih hP' (Nat.mul_pos hm hp'.pos) hc'
        (Nat.chineseRemainder hc r (p - i)).val t

def W (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

lemma half (hp : p.Prime) : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]

lemma Wpos (hP : ∀ p ∈ P, p.Prime) : 0 < W P :=
  prod_pos fun p hp ↦ lt_of_lt_of_le (by norm_num) (half (hP p hp))

lemma select (hn : 1 ≤ (n : ℝ)) (hP : ∀ p ∈ P, p.Prime) :
    ∃ Q ⊆ P, 1 ≤ 2 * n * W Q ∧ W Q * n ≤ max 1 (W P * n) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp [W]; linarith, le_max_right _ _⟩
  | @insert p P hp ih =>
    by_cases hh : 1 ≤ W P * n
    · refine ⟨insert p P, Subset.rfl, ?_, le_max_right _ _⟩
      rw [show W (insert p P) = (1 - 1 / (p : ℝ)) * W P from prod_insert hp]
      nlinarith [mul_le_mul_of_nonneg_right (half (hP p (mem_insert_self _ _)))
        (show 0 ≤ W P * n by linarith)]
    · obtain ⟨Q, hQ, hl, hu⟩ := ih fun q hq ↦ hP q (mem_insert_of_mem hq)
      rw [max_eq_left (le_of_not_ge hh)] at hu
      exact ⟨Q, hQ.trans (subset_insert _ _), hl, hu.trans (le_max_left _ _)⟩

lemma density_le (hP : ∀ p ∈ P, p.Prime ∧ k ≤ p) : density k P ≤ W P ^ k := by
  rw [W, ← prod_pow]
  refine prod_le_prod₀ (fun p hp ↦ val_nonneg (hP p hp).1 (hP p hp).2) ?_
  intro p hp
  have h : (-2 : ℝ) ≤ -(1 / (p : ℝ)) := by linarith [half (hP p hp).1]
  convert one_add_mul_le_pow h k using 1; ring

lemma amp_le (k : ℕ) (hP : ∀ p ∈ P, p.Prime) (hl : 1 ≤ 2 * n * W P) :
    amp k P ≤ (2 * (n : ℝ)) ^ (2*k) := by
  have hw := Wpos hP
  refine le_trans ?_ (pow_le_pow_left₀ (inv_nonneg.mpr hw.le)
    ((inv_le_iff_one_le_mul₀ hw).mpr hl) (2*k))
  rw [W, ← prod_inv_distrib, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
  intro p hp
  have h : 0 < 1 - 1 / (p : ℝ) := lt_of_lt_of_le (by norm_num) (half (hP p hp))
  have hu : 1 + 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ h]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu (2*k))
  convert one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (p : ℝ) by
    exact le_trans (by norm_num) (by positivity : 0 ≤ 1 / (p : ℝ))) (2*k) using 1
  push_cast
  ring

lemma prime_count (X : ℕ) (s : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    (((range X).filter (fun a ↦ ∀ i ∈ s, Nat.Prime (a+i))).card : ℝ) ≤
      count X s P 1 0 + (z + 1 : ℝ) := by
  let T := (range X).filter fun a ↦ a ≡ 0 [MOD 1] ∧ ∀ p ∈ P, ∀ i ∈ s, ¬p ∣ a + i
  have ht : ((range X).filter (fun a ↦ ∀ i ∈ s, Nat.Prime (a+i))) ⊆ T ∪ range (z+1) := by
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    by_cases h' : a ≤ z
    · exact mem_union_right _ (mem_range.mpr (by omega))
    refine mem_union_left _ (mem_filter.mpr ⟨ha, Nat.modEq_one, ?_⟩)
    intro p hp i hi hd
    obtain ⟨hp', hpz⟩ := hP p hp
    have he := ((h i hi).dvd_iff_eq hp'.ne_one).mp hd
    omega
  have h := (card_le_card ht).trans (card_union_le _ _)
  rw [card_range] at h
  change _ ≤ (T.card : ℝ) + _
  exact_mod_cast h

lemma cube (a : ℕ) (ha : 10 ≤ a) : a ^ 3 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_right (a^2) ha, Nat.mul_le_mul_right a ha]

lemma parameters (k n : ℕ) (ha : 6*k+10 ≤ Nat.log 2 n) :
    let a := Nat.log 2 n
    let z := 2 ^ (n / a ^ 3)
    let t := a ^ 2
    2 ≤ z ∧ z ^ t ≤ 2 ^ n ∧ z * 2 ^ t ≤ 2 ^ n ∧ 2 * (2*n) ^ (3*k) ≤ 2 ^ t := by
  let a := Nat.log 2 n
  change 6*k+10 ≤ a at ha
  have h10 : 10 ≤ a := by omega
  have hn : n ≠ 0 := by have := Nat.log_le_self 2 n; unfold a at *; omega
  have hc : a ^ 3 ≤ n := (cube a h10).trans (Nat.pow_log_le_self 2 hn)
  let b := n / a ^ 3
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hc)
  have ht : b * a ^ 3 ≤ n := Nat.div_mul_le_self _ _
  have ht' : b * a ^ 2 ≤ n := (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by omega : a > 0) (by decide : 2 ≤ 3))).trans ht
  have h2 : b + a ^ 2 ≤ n := by
    have h1 : b ≤ b * a ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a ^ 2 ≤ b * a ^ 2 := Nat.le_mul_of_pos_left _ hb
    nlinarith [Nat.mul_le_mul_left (b * a ^ 2) (show 2 ≤ a by omega)]
  have hh : 2 * n ≤ 2 ^ (a + 2) := by
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right 2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine ⟨Nat.le_self_pow (by omega : b ≠ 0) 2, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ht'
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) h2
  · refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hh (3*k))).trans ?_
    rw [← pow_mul, Nat.mul_comm 2, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_right a ha]

lemma errors {X z n : ℝ} (t k : ℕ) (hX : 0 ≤ X) (hz : 2 ≤ z) (hn : 1 ≤ n)
    (hzt : z ^ t ≤ X) (hzt' : z * 2 ^ t ≤ X) (ha : 2 * (2*n) ^ (3*k) ≤ 2 ^ t) :
    ((2*n) ^ (2*k) * (X + z ^ t) / 2 ^ t + (z + 1)) * n ^ k ≤ 3 * X := by
  have hz0 : 0 ≤ z := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hn' : n ^ k ≤ (2*n) ^ k := pow_le_pow_left₀ hn0 (by linarith) _
  have hn'' : n ^ k ≤ 2 ^ t := calc
    _ ≤ (2*n) ^ k := hn'
    _ ≤ (2*n) ^ (3*k) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ 2 ^ t := by linarith [show 0 ≤ (2*n) ^ (3*k) by positivity]
  have hz' : (z + 1) * n ^ k ≤ 2 * X := calc
    _ ≤ 2 * z * 2 ^ t := by gcongr; linarith
    _ ≤ _ := by linarith
  suffices (2*n) ^ (2*k) * (X + z ^ t) / 2 ^ t * n ^ k ≤ X by
    rw [add_mul]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*n) ^ (2*k) * (X + X) * (2*n) ^ k := by gcongr
    _ = X * (2 * (2*n) ^ (3*k)) := by
      rw [show 3*k = 2*k + k by omega, pow_add]; ring
    _ ≤ _ := by gcongr

lemma bound (X n z t : ℕ) (hn : 1 ≤ (n : ℝ)) (hk : k ≤ n) (hz : 2 ≤ z)
    (hzt : z ^ t ≤ X) (hzt' : z * 2 ^ t ≤ X) (ha : 2 * (2*n) ^ (3*k) ≤ 2 ^ t)
    (hs : s.card = k) (hs' : ∀ i ∈ s, i ≤ n ^ 2) :
    (((range X).filter (fun a ↦ ∀ i ∈ s, Nat.Prime (a+i))).card : ℝ) * (n : ℝ) ^ k ≤
      4 * X * max 1 (W (Nat.primesLE z \ Nat.primesLE (n ^ 2)) * n) ^ k := by
  let P := Nat.primesLE z \ Nat.primesLE (n ^ 2)
  let B := max 1 (W P * n)
  have hP : ∀ p ∈ P, p.Prime ∧ k ≤ p ∧ p ≤ z ∧ ∀ i ∈ s, i < p := by
    intro p hp
    obtain ⟨hpz, hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp hpz
    have hnp : n ^ 2 < p := lt_of_not_ge fun h ↦ hp' (Nat.mem_primesLE.mpr ⟨h, hpp⟩)
    exact ⟨hpp, hk.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hnp.le), hpz,
      fun i hi ↦ (hs' i hi).trans_lt hnp⟩
  obtain ⟨Q, hQ, hl, hu⟩ := select hn (P := P) fun p hp ↦ (hP p hp).1
  have hq := fun p hp ↦ hP p (hQ hp)
  have hprime : ∀ p ∈ Q, p.Prime := fun p hp ↦ (hq p hp).1
  have hc := prime_count X s (P := Q) (z := z) fun p hp ↦ ⟨(hq p hp).1, (hq p hp).2.2.1⟩
  have he := estimate X hs hz hq (by decide : 0 < 1) (fun p _ ↦ Nat.coprime_one_left p) 0 t
  rw [Nat.cast_one, div_one] at he
  have hd : density k Q ≤ W Q ^ k := density_le fun p hp ↦ ⟨hprime p hp, (hq p hp).2.1⟩
  have hm : (X : ℝ) * density k Q * (n : ℝ) ^ k ≤ X * B ^ k := calc
    _ ≤ (X : ℝ) * W Q ^ k * (n : ℝ) ^ k := by gcongr
    _ = X * (W Q * n) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ X * B ^ k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Wpos hprime).le (Nat.cast_nonneg _)) hu k) (by positivity)
  have herr := errors (X := X) (z := z) t k (by positivity) (by exact_mod_cast hz) hn
    (by exact_mod_cast hzt) (by exact_mod_cast hzt') (by exact_mod_cast ha)
  have herr' : amp k Q * ((X : ℝ) + (z : ℝ) ^ t) / 2 ^ t ≤
      (2 * (n : ℝ)) ^ (2*k) * (X + (z : ℝ) ^ t) / 2 ^ t := by
    have := amp_le k hprime hl
    gcongr
  have hb : 1 ≤ B ^ k := one_le_pow₀ (le_max_left _ _)
  have hh := mul_le_mul_of_nonneg_right ((abs_le.mp he).2.trans herr')
    (show 0 ≤ (n : ℝ) ^ k by positivity)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n : ℝ) ^ k)).trans ?_
  change _ ≤ 4 * X * B ^ k
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) X)]

lemma finish {c X n b : ℝ} (k L : ℕ) (hc : 0 ≤ c) (hX : 0 ≤ X) (hn : 1 ≤ n)
    (hn' : ((4 : ℝ) ^ L) ^ 2 ≤ n) (hb' : b ^ (k*L*2) ≤ n)
    (h : c * n ^ k ≤ 4 * X * max 1 b ^ k) :
    c ^ L * n ^ (k*L) ≤ X ^ L * n := by
  have hn0 : 0 ≤ n := by linarith
  have hmax : (max 1 b) ^ (k*L*2) ≤ n := by
    rcases le_total b 1 with hl|hl
    · rwa [max_eq_left hl, one_pow]
    · rwa [max_eq_right hl]
  have hroot : 4 ^ L * max 1 b ^ (k*L) ≤ n := by
    rw [← sq_le_sq₀ (by positivity) hn0, mul_pow, ← pow_mul (max 1 b), sq n]
    exact mul_le_mul hn' hmax (by positivity) hn0
  rw [pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) h L).trans ?_
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (4 ^ L), mul_assoc]
  exact mul_le_mul_of_nonneg_left hroot (by positivity)

end
end Brun

open Brun

/-- A uniform upper sieve for sets of distinct shifts, with arbitrarily small power loss. -/
theorem sieve (k L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset ℕ), s.card = k → (∀ i ∈ s, i ≤ n ^ 2) →
      ((range (2 ^ n)).filter (fun a ↦ ∀ i ∈ s, Nat.Prime (a+i))).card ^ L * n ^ (k*L) ≤
        (2 ^ n) ^ L * n := by
  by_cases hk : k = 0
  · filter_upwards [eventually_ge_atTop 1] with n hn s hs h
    rw [hk, zero_mul, pow_zero, mul_one]
    exact (Nat.pow_le_pow_left ((card_filter_le _ _).trans_eq (card_range _)) L).trans
      (Nat.le_mul_of_pos_right _ hn)
  filter_upwards [eventually_ge_atTop ((4 ^ L) ^ 2), eventually_ge_atTop k,
    eventually_ge_atTop (2 ^ (6*k+10)), eventually_ge_atTop 1,
    sieveEuler (k*L*2) (by positivity)] with n hn' hkn ha hn he s hs hs'
  let z := 2 ^ (n / (Nat.log 2 n) ^ 3)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hz, hzt, hzt', ha'⟩ := parameters k n (Nat.le_log_of_pow_le (by decide) ha)
  have h := bound (2^n) n z ((Nat.log 2 n)^2) hn1 hkn hz hzt hzt' ha' hs hs'
  have hfinal := finish k L (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn1
    (by exact_mod_cast hn') he h
  exact_mod_cast hfinal

end TLMC.P00000000102
