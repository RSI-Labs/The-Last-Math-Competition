module

public import Mathlib

@[expose] public section

namespace TLMC.P00000000103

def val (p n : ℕ) := if n = 0 then 0 else p ^ padicValNat p n

def Bit (p n z : ℕ) : Prop := ∃ r d : ℕ, n = r + d ∧ z ≤ r ∧ r < p * z ∧ p * z ∣ d

theorem isPow_iff {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (∃ i : ℕ, n = p ^ i) ↔ (0 < n ∧ val p n = n) := by
  constructor
  · rintro ⟨i, rfl⟩
    have h := pow_pos hp.pos i
    exact ⟨h, by rw [val, ite_eq_right h.ne', Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]⟩
  · rintro ⟨hn, he⟩
    exact ⟨padicValNat p n, by simpa only [val, ite_eq_right hn.ne'] using he.symm⟩

theorem divPow_iff {p : ℕ} (hp : Nat.Prime p) (i n : ℕ) :
    p ^ i ∣ n ↔ (n = 0 ∨ p ^ i ≤ val p n) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, false_or, val, ite_false, Nat.padicValNat_def,
      Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn, Nat.pow_le_pow_iff_right hp.one_lt]

private theorem bit_remainder {p n z r d : ℕ} (he : n = r + d) (hr : r < p * z)
    (hd : p * z ∣ d) : Bit p n z ↔ z ≤ r := by
  constructor
  · rintro ⟨u, v, hu, hz, hlt, a, rfl⟩
    obtain ⟨b, rfl⟩ := hd
    have hm := congrArg (fun t ↦ t % (p * z)) (hu.symm.trans he)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr] at hm
    exact hz.trans hm.le
  · exact fun hz ↦ ⟨r, d, he, hz, hr, hd⟩

theorem bits {p : ℕ} (hp : Nat.Prime p) (s : Set ℕ) (hs : s.Finite) :
    ∃ n, ∀ i : ℕ, Bit p n (p ^ i) ↔ p ^ i ∈ s := by
  have hinj : StrictMono (fun i : ℕ ↦ p ^ i) := fun _ _ h ↦
    (Nat.pow_lt_pow_iff_right hp.one_lt).mpr h
  let t := (hs.preimage hinj.injective.injOn).toFinset
  have ht (i : ℕ) : i ∈ t ↔ p ^ i ∈ s := Set.Finite.mem_toFinset _
  refine ⟨∑ j ∈ t, p ^ j, fun i ↦ ?_⟩
  -- The low part is the remainder modulo the next power of p.
  have he := (Finset.sum_filter_add_sum_filter_not t (fun j ↦ j ≤ i) (fun j ↦ p ^ j)).symm
  have hr : (∑ j ∈ t with j ≤ i, p ^ j) < p * p ^ i := by
    rw [← pow_succ']
    exact Nat.geomSum_lt hp.two_le fun j hj ↦ Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2
  have hd : p * p ^ i ∣ ∑ j ∈ t with ¬j ≤ i, p ^ j := by
    rw [← pow_succ']
    exact Finset.dvd_sum fun j hj ↦ pow_dvd_pow p (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2)
  rw [bit_remainder he hr hd, ← ht i]
  constructor
  · intro h
    by_contra hi
    apply (Nat.not_lt_of_ge h)
    refine Nat.geomSum_lt hp.two_le fun j hj ↦ ?_
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    exact lt_of_le_of_ne hji fun e ↦ hi (e ▸ hj)
  · exact fun hi ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hi, le_rfl⟩)

end TLMC.P00000000103
