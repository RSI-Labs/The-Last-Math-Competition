import Tail325
import Mathlib.Algebra.Order.Round

namespace Packing325

def W (τ : ℝ) : Set ℝ :=
  {x | Filter.liminf
    (fun q : ℕ => (q : ℝ) ^ (1 / τ) * |(q : ℝ) * x - round ((q : ℝ) * x)|)
    Filter.atTop = 0}

def Tail (τ : ℝ) (m N : ℕ) : Set ℝ :=
  ⋃ q : {q : ℕ // N ≤ q ∧ 0 < q}, ⋃ z : ℤ,
    {x : ℝ | (q : ℝ) ^ (1 / τ) * |(q : ℝ) * x - z| < (m + 1 : ℝ)⁻¹}

theorem isOpen_Tail (τ : ℝ) (m N : ℕ) : IsOpen (Tail τ m N) := by
  apply isOpen_iUnion
  intro q
  apply isOpen_iUnion
  intro z
  let f : ℝ → ℝ := fun x => (q : ℝ) ^ (1 / τ) * |(q : ℝ) * x - z|
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have heq : {x : ℝ | (q : ℝ) ^ (1 / τ) * |(q : ℝ) * x - z| < (m + 1 : ℝ)⁻¹} =
      f ⁻¹' Set.Iio ((m + 1 : ℝ)⁻¹) := rfl
  rw [heq]
  exact isOpen_Iio.preimage hf

theorem dense_Tail (τ : ℝ) (m N : ℕ) : Dense (Tail τ m N) := by
  rw [dense_iff_inter_open]
  intro U hU hopen
  rcases hopen with ⟨x, hx⟩
  obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨x, hx⟩
  let k : ℕ := max N 1
  let qNat : ℕ := r.den * k
  let z : ℤ := (r.num : ℤ) * (k : ℤ)
  have hkN : N ≤ k := Nat.le_max_left _ _
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have hqpos : 0 < qNat := Nat.mul_pos r.den_pos hkpos
  have hqN : N ≤ qNat := by
    dsimp [qNat]
    have hd : 1 ≤ r.den := Nat.succ_le_iff.mpr r.den_pos
    calc
      N ≤ k := hkN
      _ = 1 * k := by simp
      _ ≤ r.den * k := Nat.mul_le_mul_right k hd
  refine ⟨r, hrU, ?_⟩
  refine Set.mem_iUnion.mpr ⟨⟨qNat, hqN, hqpos⟩, Set.mem_iUnion.mpr ⟨z, ?_⟩⟩
  have hr : (r : ℝ) = (r.num : ℝ) / r.den := by
    exact Rat.cast_def r
  have hz : (z : ℝ) = (r.num : ℝ) * k := by
    simp [z]
  have hzero : (qNat : ℝ) * ((r.num : ℝ) / r.den) = (r.num : ℝ) * k := by
    dsimp [qNat]
    push_cast
    field_simp
  change (qNat : ℝ) ^ (1 / τ) * |(qNat : ℝ) * (r : ℝ) - (z : ℝ)| < _
  rw [hr, hz, hzero]
  simp; positivity

theorem residual_W (τ : ℝ) : W τ ∈ residual ℝ := by
  have hall : (⋂ m : ℕ, ⋂ N : ℕ, Tail τ m N) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun m => countable_iInter_mem.mpr fun N =>
      residual_of_dense_open (isOpen_Tail τ m N) (dense_Tail τ m N)
  apply Filter.mem_of_superset hall
  intro x hx
  apply tail_zero _ (fun q => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _))
  intro m N
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx m) N)
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hq
  refine ⟨q.val,q.property.1,lt_of_le_of_lt ?_ hz⟩
  exact mul_le_mul_of_nonneg_left (round_le _ z) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
end Packing325
