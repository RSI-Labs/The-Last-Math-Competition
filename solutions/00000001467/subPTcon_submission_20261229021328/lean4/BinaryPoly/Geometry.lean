import Mathlib.Analysis.Convex.Extreme
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The polytope is an actual convex hull in a real coordinate space. We prove
that its labels are exactly its extreme points. Two labels are adjacent
when they are distinct and the segment joining them is a face.
-/

noncomputable section
open scoped Classical
open Set

namespace TLMC.P00000001467

private theorem max_mix {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = 1) (hu : u ≤ c) (hv : v ≤ c) :
    a*u + b*v ≤ c ∧ (a*u + b*v = c → u = c ∧ v = c) := by
  have t : a*c + b*c = c := by rw [← add_mul, h, one_mul]
  refine ⟨(add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
    (mul_le_mul_of_nonneg_left hv hb.le)).trans_eq t, ?_⟩
  intro e
  constructor
  · by_contra ne
    have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne hu ne) ha)
      (mul_le_mul_of_nonneg_left hv hb.le)
    linarith
  · by_contra ne
    have := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu ha.le)
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne hv ne) hb)
    linarith

/-- Passing from generators to their hull takes the maximizers of
a linear functional to a face. -/
theorem face_of_max {E : Type} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (f : E →ₗ[ℝ] ℝ) (c : ℝ) (sub : T ⊆ S)
    (upper : ∀ x ∈ S, f x ≤ c) (eq : ∀ x ∈ S, f x = c ↔ x ∈ T) :
    IsExtreme ℝ (convexHull ℝ S) (convexHull ℝ T) := by
  have flat : convexHull ℝ T ⊆ {x | f x = c} :=
    convexHull_min (fun x hx => (eq x (sub hx)).mpr hx) (convex_hyperplane f.isLinear c)
  have bound : convexHull ℝ S ⊆ {x | f x ≤ c ∧ (f x = c → x ∈ convexHull ℝ T)} := by
    refine convexHull_min (fun x hx => ⟨upper x hx, fun e =>
      subset_convexHull ℝ T ((eq x hx).mp e)⟩) ?_
    apply convex_iff_forall_pos.mpr
    rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
    have q := max_mix ha hb hab hx hy
    simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul]
    refine ⟨q.1, fun e => ?_⟩
    have pair := q.2 e
    exact convex_convexHull ℝ T (ex pair.1) (ey pair.2) ha.le hb.le hab
  refine ⟨convexHull_mono sub, ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
  have e : f (a • x + b • y) = c := flat hz
  simp only [map_add, map_smul, smul_eq_mul] at e
  have pair := (max_mix ha hb hab (bound hx).1 (bound hy).1).2 e
  exact ⟨(bound hx).2 pair.1, (bound hy).2 pair.2⟩

/-- A finite labelled set of distinct binary vectors. The labels and
coordinates are independent types, with no full-dimensionality condition. -/
structure Poly (ι V : Type) where
  pt : V → ι → ℝ
  inj : Function.Injective pt
  bit : ∀ x i, pt x i = 0 ∨ pt x i = 1

namespace Poly
variable {ι V : Type} (P : Poly ι V)

def hull : Set (ι → ℝ) := convexHull ℝ (range P.pt)

def dim : ℕ := Module.finrank ℝ (affineSpan ℝ P.hull).direction

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ IsExtreme ℝ P.hull (segment ℝ (P.pt x) (P.pt y))
  symm := fun x y h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩
  loopless := fun _ h => h.1 rfl

/-- A signed sum of coordinates, maximizing agreement with x on J. -/
def score (x : V) (J : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ J, if P.pt x i = 0 then -(LinearMap.proj i) else LinearMap.proj i

theorem score_spec (x z : V) (J : Finset ι) :
    P.score x J (P.pt z) ≤ P.score x J (P.pt x) ∧
    (P.score x J (P.pt z) = P.score x J (P.pt x) ↔
      ∀ i ∈ J, P.pt z i = P.pt x i) := by
  let L (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
    if P.pt x i = 0 then -(LinearMap.proj i) else LinearMap.proj i
  have one (i : ι) : L i (P.pt z) ≤ L i (P.pt x) ∧
      (L i (P.pt z) = L i (P.pt x) ↔ P.pt z i = P.pt x i) := by
    rcases P.bit x i with hx | hx <;> rcases P.bit z i with hz | hz <;>
      norm_num [L, hx, hz]
  change (∑ i ∈ J, L i) (P.pt z) ≤ (∑ i ∈ J, L i) (P.pt x) ∧
    ((∑ i ∈ J, L i) (P.pt z) = (∑ i ∈ J, L i) (P.pt x) ↔ _)
  simp only [LinearMap.sum_apply]
  have le : ∀ i ∈ J, L i (P.pt z) ≤ L i (P.pt x) := fun i _ => (one i).1
  refine ⟨Finset.sum_le_sum le, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le le]
  exact forall_congr' fun i => forall_congr' fun _ => (one i).2

variable [Fintype ι]

theorem peak_iff (x z : V) :
    P.score x Finset.univ (P.pt z) = P.score x Finset.univ (P.pt x) ↔ z = x := by
  rw [(P.score_spec x z Finset.univ).2]
  exact ⟨fun h => P.inj (funext fun i => h i (Finset.mem_univ i)), by rintro rfl; simp⟩

theorem strict_peak {x z : V} (ne : z ≠ x) :
    P.score x Finset.univ (P.pt z) < P.score x Finset.univ (P.pt x) :=
  lt_of_le_of_ne (P.score_spec x z _).1 (mt (P.peak_iff x z).mp ne)

theorem vertex (x : V) : P.pt x ∈ P.hull.extremePoints ℝ := by
  apply isExtreme_singleton.mp
  rw [← convexHull_singleton (𝕜 := ℝ) (P.pt x)]
  apply face_of_max (P.score x Finset.univ) (P.score x Finset.univ (P.pt x))
  · exact singleton_subset_iff.mpr (mem_range_self x)
  · rintro _ ⟨z, rfl⟩
    exact (P.score_spec x z _).1
  · rintro _ ⟨z, rfl⟩
    rw [P.peak_iff, mem_singleton_iff, P.inj.eq_iff]

theorem vertices : P.hull.extremePoints ℝ = range P.pt := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨x, rfl⟩
  exact P.vertex x

def vertexEquiv : V ≃ P.hull.extremePoints ℝ :=
  Equiv.ofBijective (fun x => ⟨P.pt x, P.vertex x⟩) (by
    refine ⟨fun x y e => P.inj (congrArg Subtype.val e), ?_⟩
    rintro ⟨z, hz⟩
    rw [P.vertices] at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩)

end Poly
end TLMC.P00000001467
