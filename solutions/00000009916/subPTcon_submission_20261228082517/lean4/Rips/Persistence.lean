import Rips.Homology
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
We use nonnegative real scales and the closed distance convention.
An interleaving is specified by its two natural families of linear maps
and the two composition laws. The obstruction only needs one composition
at one scale, even for an intermediate complex with unrelated vertices.
-/

noncomputable section

namespace TLMC.P00000009916
open Module

variable {V W : Type}

/-- A filtration on a fixed ambient vertex set. The values at negative
parameters do not enter the interleaving conditions. -/
structure Filtration (V : Type) where
  stage : ℝ → Cx V
  mono : Monotone stage

/-- The Vietoris–Rips flag filtration. -/
def rips (V : Type) [MetricSpace V] : Filtration V where
  stage r :=
    { face := fun s => ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r
      empty := by simp
      down := fun sub face x hx y hy => face x (sub hx) y (sub hy) }
  mono := by
    intro a b ab s h x hx y hy
    exact (h x hx y hy).trans ab

theorem rips_edge [MetricSpace V] {r : ℝ} {x y : V} :
    ((rips V).stage r).Edge x y ↔ x ≠ y ∧ dist x y ≤ r := by
  constructor
  · intro h
    exact ⟨h.1, h.2 x (by simp) y (by simp)⟩
  · rintro ⟨ne, d⟩
    have hr := dist_nonneg.trans d
    refine ⟨ne, ?_⟩
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    all_goals first | exact d | exact (dist_comm _ _).le.trans d | simpa using hr

variable (F : Type) [Field F] [Fintype V] [Fintype W]

abbrev AtH (X : Filtration V) (r : ℝ) := H1 F (X.stage r)

def transition (X : Filtration V) {r s : ℝ} (h : r ≤ s) :
    AtH F X r →ₗ[F] AtH F X s :=
  includeH1 F (X.mono h)

abbrev Shift (X : Filtration V) (Y : Filtration W) (c : ℝ) :=
  ∀ r : ℝ, AtH F X r →ₗ[F] AtH F Y (c*r)

variable {X : Filtration V} {Y : Filtration W} {c : ℝ}

theorem doubleShift {r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) : r ≤ c*(c*r) := by
  have first := le_mul_of_one_le_left hr hc
  exact first.trans (le_mul_of_one_le_left (hr.trans first) hc)

def Natural (hc : 1 ≤ c) (f : Shift F X Y c) : Prop :=
  ∀ (r s : ℝ), 0 ≤ r → ∀ h : r ≤ s,
    (f s).comp (transition F X h) =
      (transition F Y (mul_le_mul_of_nonneg_left h (zero_le_one.trans hc))).comp (f r)

def RoundTrip (hc : 1 ≤ c) (f : Shift F X Y c) (g : Shift F Y X c) : Prop :=
  ∀ (r : ℝ) (hr : 0 ≤ r),
    (g (c*r)).comp (f r) = transition F X (doubleShift hc hr)

/-- A multiplicative c-interleaving on persistent first homology. -/
structure Interleaving (X : Filtration V) (Y : Filtration W) (c : ℝ) where
  scale : 1 ≤ c
  forward : Shift F X Y c
  backward : Shift F Y X c
  forward_nat : Natural F scale forward
  backward_nat : Natural F scale backward
  source_law : RoundTrip F scale forward backward
  target_law : RoundTrip F scale backward forward

theorem transition_comp (A : Filtration V) {r s t : ℝ} (rs : r ≤ s) (st : s ≤ t) :
    (transition F A st).comp (transition F A rs) = transition F A (rs.trans st) :=
  includeH1_comp F _ _

/-- The original filtration itself is always a valid approximation. -/
def selfShift (A : Filtration V) (hc : 1 ≤ c) : Shift F A A c :=
  fun r => if hr : 0 ≤ r then transition F A (le_mul_of_one_le_left hr hc) else 0

theorem self_natural (A : Filtration V) (hc : 1 ≤ c) :
    Natural F hc (selfShift F A hc) := by
  intro r s hr rs
  simp only [selfShift, dif_pos hr, dif_pos (hr.trans rs), transition_comp]

theorem self_law (A : Filtration V) (hc : 1 ≤ c) :
    RoundTrip F hc (selfShift F A hc) (selfShift F A hc) := by
  intro r hr
  have hcr := mul_nonneg (zero_le_one.trans hc) hr
  simp only [selfShift, dif_pos hr, dif_pos hcr, transition_comp]

def selfInterleaving (A : Filtration V) (hc : 1 ≤ c) : Interleaving F A A c :=
  ⟨hc, selfShift F A hc, selfShift F A hc, self_natural F A hc, self_natural F A hc,
    self_law F A hc, self_law F A hc⟩

/-- Abstract rank obstruction. No inclusion of the intermediate complex
into either endpoint is required, nor must it be a flag complex. -/
theorem factor_edges {A B : Cx V} (D : Cx W)
    (h : A ≤ B) (free : ∀ x y z, ¬ B.Tri x y z)
    (f : H1 F A →ₗ[F] H1 F D) (g : H1 F D →ₗ[F] H1 F B)
    (law : g.comp f = includeH1 F h) :
    finrank F (cycles F A) ≤ edgeCount D := by
  have inj : Function.Injective (f.comp (boundaries F A).mkQ) := by
    intro a b eq
    apply survives F h free
    rw [← law]
    exact congrArg g eq
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans (h1_le_edges F D)

theorem interleaving_edges (I : Interleaving F X Y c)
    (r : ℝ) (hr : 0 ≤ r) (free : ∀ x y z, ¬ (X.stage (c*(c*r))).Tri x y z) :
    finrank F (cycles F (X.stage r)) ≤ edgeCount (Y.stage (c*r)) :=
  factor_edges F _ (X.mono (doubleShift I.scale hr)) free
    (I.forward r) (I.backward (c*r)) (I.source_law r hr)

end TLMC.P00000009916
