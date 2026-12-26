import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Cover6946

/-- Points in the closed unit square. -/
def Square := {z : ℝ × ℝ // 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1}

def sqDist (p x : ℝ × ℝ) : ℝ := (x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2

/-- Squared Euclidean covering radius of a singleton center in the unit square. -/
noncomputable def coverSq (p : Square) : ℝ :=
  sSup (Set.range fun x : Square => sqDist p.1 x.1)

private theorem sq_le_one_of_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : (x - y) ^ 2 ≤ 1 := by
  have habs : |x - y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  exact (sq_le_one_iff_abs_le_one (x - y)).2 habs

theorem coverSq_bdd (p : Square) :
    BddAbove (Set.range fun x : Square => sqDist p.1 x.1) := by
  refine ⟨2, ?_⟩
  rintro r ⟨x, rfl⟩
  rcases p.2 with ⟨hp10, hp11, hp20, hp21⟩
  rcases x.2 with ⟨hx10, hx11, hx20, hx21⟩
  simp only [sqDist]
  have h1 := sq_le_one_of_mem hx10 hx11 hp10 hp11
  have h2 := sq_le_one_of_mem hx20 hx21 hp20 hp21
  linarith

theorem coverSq_ge_corner (p : Square) (c : ℝ × ℝ)
    (hc : c.1 = 0 ∨ c.1 = 1) (hd : c.2 = 0 ∨ c.2 = 1) :
    sqDist p.1 c ≤ coverSq p := by
  have hmem : sqDist p.1 c ∈ Set.range (fun x : Square => sqDist p.1 x.1) := by
    refine ⟨⟨c, ?_⟩, rfl⟩
    rcases hc with h | h <;> rcases hd with k | k <;> simp [h, k]
  exact le_csSup (coverSq_bdd p) hmem

private theorem midpoint_upper :
    ∀ x : Square, sqDist ((1 / 2 : ℝ), (1 / 2 : ℝ)) x.1 ≤ 1 / 2 := by
  intro x
  rcases x.2 with ⟨hx10, hx11, hx20, hx21⟩
  simp only [sqDist]
  have ha : |x.1.1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |x.1.2 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have ha' : (x.1.1 - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    by
      have h := (sq_le_sq₀ (abs_nonneg (x.1.1 - 1 / 2))
        (by norm_num : 0 ≤ (1 / 2 : ℝ))).2 ha
      simpa [sq_abs] using h
  have hb' : (x.1.2 - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    by
      have h := (sq_le_sq₀ (abs_nonneg (x.1.2 - 1 / 2))
        (by norm_num : 0 ≤ (1 / 2 : ℝ))).2 hb
      simpa [sq_abs] using h
  nlinarith

theorem coverSq_midpoint : coverSq ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num⟩ = 1 / 2 := by
  apply le_antisymm
  · unfold coverSq
    refine csSup_le ?_ ?_
    · exact ⟨sqDist ((1 / 2 : ℝ), (1 / 2 : ℝ)) (0, 0), by
        exact ⟨⟨(0, 0), by norm_num⟩, rfl⟩⟩
    · rintro r ⟨x, rfl⟩
      exact midpoint_upper x
  · have h := coverSq_ge_corner
    have hcorner := h ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num⟩ (0, 0)
      (Or.inl rfl) (Or.inl rfl)
    norm_num [sqDist] at hcorner ⊢
    exact hcorner

theorem coverSq_lower_bound (p : Square) : 1 / 2 ≤ coverSq p := by
  have h00 := coverSq_ge_corner p (0, 0) (Or.inl rfl) (Or.inl rfl)
  have h11 := coverSq_ge_corner p (1, 1) (Or.inr rfl) (Or.inr rfl)
  have hp := p.2
  simp only [sqDist] at h00 h11
  nlinarith [sq_nonneg (p.1.1 - 1 / 2), sq_nonneg (p.1.2 - 1 / 2)]

theorem coverSq_eq_midpoint_iff (p : Square) :
    coverSq p = 1 / 2 ↔ p.1 = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  constructor
  · intro h
    have h00 := coverSq_ge_corner p (0, 0) (Or.inl rfl) (Or.inl rfl)
    have h11 := coverSq_ge_corner p (1, 1) (Or.inr rfl) (Or.inr rfl)
    simp only [sqDist] at h00 h11
    have hp := p.2
    apply Prod.ext <;> nlinarith [sq_nonneg (p.1.1 - 1 / 2), sq_nonneg (p.1.2 - 1 / 2)]
  · intro hp
    have hsub : p = ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num⟩ := Subtype.ext hp
    rw [hsub, coverSq_midpoint]

theorem unique_minimizer (p : Square)
    (hmin : ∀ q : Square, coverSq p ≤ coverSq q) :
    p.1 = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  have hcenter := hmin ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by norm_num⟩
  have hlow := coverSq_lower_bound p
  have heq : coverSq p = 1 / 2 := by rw [coverSq_midpoint] at hcenter; linarith
  exact coverSq_eq_midpoint_iff p |>.mp heq

end Cover6946
