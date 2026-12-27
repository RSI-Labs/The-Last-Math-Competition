module

public import Main.Algebra
public import Main.Series
public import Main.Arithmetic
public import Main.Bounds

public section
namespace TLMC.P00000000108

/-- Irrationality for every integral base at least two, with exponents starting at one. -/
theorem main (a : ℤ) (ha : 2 ≤ a) :
    Irrational (∑' k : ℕ, 1 / ((a : ℝ) ^ (k + 1) + 1)) := by
  rintro ⟨r, hr⟩
  have hq : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hz : (a : ℝ) ∈ Z := ⟨a, rfl⟩
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hs : (r.den : ℝ) * value a ∈ Z := by
    unfold value
    rw [← hr, Rat.cast_def, mul_div_cancel₀ _ hb.ne']
    exact ⟨r.num, rfl⟩
  obtain ⟨n, hn⟩ := small hq hb
  have hd : (r.den : ℝ) ∈ Z := RingHom.mem_range.mpr ⟨(r.den : ℤ), Int.cast_natCast _⟩
  obtain ⟨s, hsum, hint⟩ := clear_term hq hz hd hs n
  exact impossible hint (hn s hsum)

/-- The convention with an extra term at exponent zero gives the same conclusion. -/
theorem from_zero (a : ℤ) (ha : 2 ≤ a) :
    Irrational (∑' k : ℕ, 1 / ((a : ℝ) ^ k + 1)) := by
  have hq : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h : Summable (fun k : ℕ ↦ 1 / ((a : ℝ) ^ k + 1)) :=
    (summable_nat_add_iff 1).mp (hasSum_plus hq).summable
  rw [h.tsum_eq_zero_add]
  convert (main a ha).ratCast_add (1 / 2) using 2
  norm_num

end TLMC.P00000000108
