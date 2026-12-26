import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open Set Filter Topology

namespace Graph1210

def windowPoints (g : ℕ → ℕ) (N : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ n : ℕ, N ≤ n ∧ n ≤ 2 * N ∧
    (g n : ℝ) ≤ Real.sqrt (N : ℝ) ∧
    p = (((n - N : ℕ) : ℝ) / (N : ℝ), (g n : ℝ) / Real.sqrt (N : ℝ))}

def horizontalSegment : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)

noncomputable def windowHausdorff (g : ℕ → ℕ) (N : ℕ) : ℝ :=
  Metric.hausdorffDist (windowPoints g N) horizontalSegment

theorem window_hausdorff_bound (g : ℕ → ℕ) (hg : ∀ n, g n ≤ 2)
    {N : ℕ} (hN : 4 ≤ N) :
    windowHausdorff g N ≤ 1 / (N : ℝ) + 2 / Real.sqrt (N : ℝ) := by
  let r : ℝ := 1 / (N : ℝ) + 2 / Real.sqrt (N : ℝ)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hdivpos : (0 : ℝ) < Real.sqrt (N : ℝ) := lt_of_lt_of_le (by norm_num) hsqrt2
  apply Metric.hausdorffDist_le_of_mem_dist (r := r) (by dsimp [r]; positivity)
  · intro p hp
    rcases hp with ⟨n, hn₁, hn₂, hclip, rfl⟩
    have hgn := hg n
    let x : ℝ := ((n - N : ℕ) : ℝ) / (N : ℝ)
    let y : ℝ := (g n : ℝ) / Real.sqrt (N : ℝ)
    have hsub : n - N ≤ N := by omega
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]
      apply (div_le_one hNr).2
      exact_mod_cast hsub
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 2 / Real.sqrt (N : ℝ) := by
      dsimp [y]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hgn) (Real.sqrt_nonneg _)
    refine ⟨(x, 0), ?_, ?_⟩
    · exact ⟨⟨hx0,hx1⟩,rfl⟩
    · change dist (x,y) (x,(0:ℝ)) ≤ r
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
      exact max_le (by dsimp [r]; positivity) (hy1.trans (le_add_of_nonneg_left (by positivity)))
  · intro q hq
    change q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ ({0} : Set ℝ) at hq
    rcases hq with ⟨hx, hy⟩
    rcases q with ⟨x, y⟩
    change x ∈ Icc (0:ℝ) 1 at hx
    change y ∈ ({0} : Set ℝ) at hy
    have hy0 : y = 0 := by simpa using hy
    subst y
    rcases hx with ⟨hx0, hx1⟩
    let t : ℝ := x * (N : ℝ)
    let k : ℕ := Nat.floor t
    let n : ℕ := N + k
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have htN : t ≤ (N : ℝ) := by
      dsimp [t]
      calc
        x * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = (N : ℝ) := by ring
    have hkN : k ≤ N := Nat.floor_le_of_le htN
    have hn₁ : N ≤ n := by dsimp [n]; omega
    have hn₂ : n ≤ 2 * N := by dsimp [n]; omega
    have hfloorlo : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hfloorhi : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hxlo : (k : ℝ) / (N : ℝ) ≤ x := by
      apply (div_le_iff₀ hNr).2
      dsimp [t] at hfloorlo ⊢
      nlinarith
    have hxhi : x ≤ (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div]
      apply (le_div_iff₀ hNr).2
      dsimp [t] at hfloorhi ⊢
      nlinarith
    have hxerr : |x - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hsub : n - N = k := by dsimp [n]; omega
    have hgn : g n ≤ 2 := hg n
    have hclip : (g n : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (show (g n : ℝ) ≤ 2 by exact_mod_cast hgn).trans hsqrt2
    let y : ℝ := (g n : ℝ) / Real.sqrt (N : ℝ)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 2 / Real.sqrt (N : ℝ) := by
      dsimp [y]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hgn) (Real.sqrt_nonneg _)
    have hp : (((k : ℝ) / (N : ℝ)), y) ∈ windowPoints g N := by
      refine ⟨n, hn₁, hn₂, hclip, ?_⟩
      simp [hsub, y]
    refine ⟨((k : ℝ) / (N : ℝ), y), hp, ?_⟩
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy0]
    exact max_le (hxerr.trans (le_add_of_nonneg_right (by positivity)))
      (hy1.trans (le_add_of_nonneg_left (by positivity)))

@[simp]
theorem inv_sqrt_tendsto_zero :
    Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem windowHausdorff_tendsto_zero (g : ℕ → ℕ) (hg : ∀ n, g n ≤ 2) :
    Tendsto (windowHausdorff g) atTop (𝓝 0) := by
  have hR : Tendsto (fun N : ℕ => 1 / (N : ℝ) + 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := inv_sqrt_tendsto_zero.const_mul 2
    simpa [div_eq_mul_inv] using h1.add h2
  have hbound : ∀ᶠ N : ℕ in atTop,
      windowHausdorff g N ≤ 1 / (N : ℝ) + 2 / Real.sqrt (N : ℝ) := by
    exact eventually_atTop.2 ⟨4, fun N hN => window_hausdorff_bound g hg hN⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Filter.Eventually.of_forall fun N => Metric.hausdorffDist_nonneg) hbound

end Graph1210
