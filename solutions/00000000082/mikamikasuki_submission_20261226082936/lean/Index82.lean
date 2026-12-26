import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
A finite-index subgroup of a group acting cocompactly also acts cocompactly.
The compact set is the union of the translates of the original compact set by
representatives of the finite quotient.
-/

namespace Index82

open Set

/-- If `G` acts continuously and cocompactly on `X`, then the kernel of any
homomorphism from `G` to a finite group also acts cocompactly. -/
theorem compact_cocompact_for_finite_quotient_kernel
    {G F X : Type*} [Group G] [Group F] [Fintype F]
    [TopologicalSpace X] [MulAction G X]
    (φ : G →* F) (K : Set X) (hK : IsCompact K)
    (hcont : ∀ g : G, Continuous fun x : X => g • x)
    (hcocompact : ∀ x : X, ∃ g : G, g • x ∈ K) :
    ∃ L : Set X, IsCompact L ∧ ∀ x : X, ∃ g : φ.ker, (g : G) • x ∈ L := by
  classical
  let rep (q : Set.range φ) : G := Classical.choose q.property
  have rep_spec (q : Set.range φ) : φ (rep q) = q.val :=
    Classical.choose_spec q.property
  let L : Set X := ⋃ q : Set.range φ, (fun z : X => (rep q)⁻¹ • z) '' K
  have hL : IsCompact L := by
    dsimp [L]
    exact isCompact_iUnion fun q => hK.image (hcont ((rep q)⁻¹))
  refine ⟨L, hL, ?_⟩
  intro x
  obtain ⟨g, hg⟩ := hcocompact x
  let q : Set.range φ := ⟨φ g, ⟨g, rfl⟩⟩
  let h : G := (rep q)⁻¹ * g
  have hr : φ (rep q) = φ g := by
    simpa [q] using rep_spec q
  have hker : h ∈ φ.ker := by
    change φ h = 1
    dsimp [h]
    rw [map_mul, map_inv, hr]
    simp
  refine ⟨⟨h, hker⟩, ?_⟩
  change h • x ∈ L
  change ((rep q)⁻¹ * g) • x ∈ L
  rw [mul_smul]
  dsimp [L]
  exact mem_iUnion.mpr ⟨q, ⟨g • x, hg, rfl⟩⟩

end Index82
