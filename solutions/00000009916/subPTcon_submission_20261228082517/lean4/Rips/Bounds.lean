import Rips.Bipartite
import Mathlib.Tactic.Ring

/-!
A peak edge budget for arbitrary complexes is a relaxation of the total
edge budget for filtered graphs. Both budgets are quadratic in the
worst case, uniformly over the indicated interval of error parameters.
-/

noncomputable section
open scoped Classical

namespace TLMC.P00000009916

variable {V W : Type}

/-- A graph determines its flag complex at each nonnegative scale. -/
def Flag (Y : Filtration W) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ s : Set W,
    (∀ x ∈ s, (Y.stage t).face {x}) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (Y.stage t).Edge x y) →
    (Y.stage t).face s

theorem rips_flag (V : Type) [MetricSpace V] : Flag (rips V) := by
  intro t ht s _ edges x hx y hy
  by_cases h : x = y
  · simpa [h] using ht
  · exact (rips_edge.mp (edges x hx y hy h)).2

/-- The union over nonnegative scales counts each edge only once. -/
def accumulated (Y : Filtration W) : Cx W where
  face s := ∃ t : ℝ, 0 ≤ t ∧ (Y.stage t).face s
  empty := ⟨0, le_rfl, (Y.stage 0).empty⟩
  down := by
    rintro s u sub ⟨t, ht, hu⟩
    exact ⟨t, ht, (Y.stage t).down sub hu⟩

theorem edgeCount_mono [Fintype W] {A B : Cx W} (h : A ≤ B) :
    edgeCount A ≤ edgeCount B := by
  let f : EdgeIndex A → EdgeIndex B := fun p =>
    ⟨p.val, p.property.1, p.property.2.1, h _ p.property.2.2⟩
  apply Fintype.card_le_of_injective f
  intro p q e
  exact Subtype.ext (congrArg (fun u : EdgeIndex B => u.val) e)

variable (F : Type) [Field F]

/-- Only a factorization at one pair of scales is needed. In particular,
the intermediate complex need not belong to a nested filtration. -/
theorem single_stage_lower {m n : ℕ} {r s : ℝ}
    (lo : 1 ≤ r) (rs : r ≤ s) (hi : s < 2) [Fintype W] (D : Cx W)
    (f : AtH F (rips (Pt m n)) r →ₗ[F] H1 F D)
    (g : H1 F D →ₗ[F] AtH F (rips (Pt m n)) s)
    (law : g.comp f = transition F (rips (Pt m n)) rs) :
    m*n ≤ edgeCount D :=
  (many_cycles F m n lo).trans
    (factor_edges F D ((rips (Pt m n)).mono rs) (no_triangles m n hi) f g law)

/-- At the middle scale the approximant must have at least m*n edges. -/
theorem bipartite_lower {m n : ℕ} {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    [Fintype W] {Y : Filtration W} (I : Interleaving F (rips (Pt m n)) Y (1+ε)) :
    m*n ≤ edgeCount (Y.stage ((1+ε)*(9/8))) := by
  have hc : 1+ε ≤ 5/4 := by linarith
  have hr : (1+ε)*((1+ε)*(9/8)) < 2 := calc
    _ ≤ (5/4 : ℝ)*((5/4)*(9/8)) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by norm_num)) (by positivity) (by norm_num)
    _ < 2 := by norm_num
  exact single_stage_lower F (by norm_num) (doubleShift I.scale (by norm_num)) hr _
    (I.forward (9/8)) (I.backward _) (I.source_law _ (by norm_num))

/-- A relaxed per-input budget. The approximating complexes can have
arbitrary finite vertex sets. Only H₁ and the peak edge count matter. -/
def Admits (V : Type) [Fintype V] [MetricSpace V] (ε : ℝ) (b : ℕ) : Prop :=
  ∃ (W : Type) (w : Fintype W) (Y : Filtration W),
    letI := w
    Nonempty (Interleaving F (rips V) Y (1+ε)) ∧
      ∀ t : ℝ, 0 ≤ t → edgeCount (Y.stage t) ≤ b

/-- Worst-case guarantee for all n-point metric spaces. -/
def Budget (n : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [MetricSpace V], Fintype.card V = n → Admits F V ε b

/-- A filtered graph on any finite vertex set, with its clique filtration.
The cost is the total number of distinct edges ever present. -/
def GraphBudget (n : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [MetricSpace V], Fintype.card V = n →
    ∃ (W : Type) (w : Fintype W) (Y : Filtration W),
      letI := w
      Flag Y ∧ Nonempty (Interleaving F (rips V) Y (1+ε)) ∧ edgeCount (accumulated Y) ≤ b

theorem relax {n b : ℕ} {ε : ℝ} (h : GraphBudget F n ε b) : Budget F n ε b := by
  intro V v d card
  obtain ⟨W, w, Y, _, I, bound⟩ := h V card
  letI : Fintype W := w
  refine ⟨W, w, Y, I, ?_⟩
  intro t ht
  exact (edgeCount_mono (show Y.stage t ≤ accumulated Y from
    fun _ hs => ⟨t, ht, hs⟩)).trans bound

/-- Keeping every Rips edge always suffices. -/
theorem graph_upper (n : ℕ) {ε : ℝ} (pos : 0 < ε) : GraphBudget F n ε (n^2) := by
  intro V v d card
  refine ⟨V, v, rips V, rips_flag V, ⟨selfInterleaving F _ (by linarith)⟩, ?_⟩
  simpa only [card] using edgeCount_le (accumulated (rips V))

theorem input_lower {m n b : ℕ} {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    (h : Admits F (Pt m n) ε b) : m*n ≤ b := by
  obtain ⟨W, w, Y, ⟨I⟩, bound⟩ := h
  letI : Fintype W := w
  exact (bipartite_lower F pos small I).trans (bound _ (by positivity))

/-- A 68-point witness beats the literal bound 4·68/(1/4) = 1088. -/
theorem witness68 :
    Fintype.card (Pt 33 33) = 68 ∧
    Module.finrank F (AtH F (rips (Pt 33 33)) (9/8)) = 1089 ∧
    4 * (68 : ℝ) / (1/4) = 1088 ∧ ¬ Admits F (Pt 33 33) (1/4) 1088 := by
  refine ⟨card_pt 33 33, ?_, by norm_num, ?_⟩
  · exact betti_one F 33 33 (by norm_num) (by norm_num)
  · intro h
    have bad := input_lower F (by norm_num) le_rfl h
    norm_num at bad

theorem balanced_lower {n b : ℕ} {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    (hn : 2 ≤ n) (h : Budget F n ε b) :
    ((n-2)/2) * ((n-1)/2) ≤ b := by
  apply input_lower F pos small
  apply h
  rw [card_pt]
  omega

/-- A uniform quadratic estimate for both parities of the input size. -/
theorem quadratic_lower {n b : ℕ} {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    (hn : 6 ≤ n) (h : Budget F n ε b) : n^2 ≤ 16*b := by
  let a := (n-2)/2
  let d := (n-1)/2
  have l : n ≤ 4*a := by unfold a; omega
  have r : n ≤ 4*d := by unfold d; omega
  have bound : a*d ≤ b := balanced_lower F pos small (by omega) h
  calc
    n^2 = n*n := pow_two _
    _ ≤ (4*a)*(4*d) := Nat.mul_le_mul l r
    _ = 16*(a*d) := by ring
    _ ≤ 16*b := Nat.mul_le_mul_left 16 bound

/-- The least worst-case graph budget exists and has quadratic order. -/
theorem quadratic_optimum {n : ℕ} {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/4)
    (hn : 6 ≤ n) :
    ∃ b : ℕ, IsLeast {k | GraphBudget F n ε k} b ∧ n^2 ≤ 16*b ∧ b ≤ n^2 := by
  have upper := graph_upper F n pos
  have ex : ∃ k, GraphBudget F n ε k := ⟨_, upper⟩
  have best := Nat.find_spec ex
  refine ⟨Nat.find ex, ⟨best, ?_⟩, quadratic_lower F pos small hn (relax F best),
    Nat.find_min' ex upper⟩
  exact fun _ h => Nat.find_min' ex h

end TLMC.P00000009916
