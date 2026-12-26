import Labels
import Coverage
import VertexLink
import Lift
import SimpleFaces
import Assembly
import SeamPerm
import Link
import Euler
import Family
import Octa
import Chain
import Matching
import Faces
import Connect
import Tree
import Global

namespace Rings157

/-- Each vertex has precisely three or five distinct neighbors. -/
def AllowedDegrees {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ F : Finset V, (∀ w, w ∈ F ↔ G.Adj v w) ∧
    (F.card = 3 ∨ F.card = 5)

theorem family_degrees (k : ℕ) : AllowedDegrees (graph k) :=
  fun v => ⟨neighbors v, neighbors_iff v, counts v⟩

theorem unbounded_orders (N : ℕ) :
    ∃ k : ℕ, N < Fintype.card (Site k) ∧ AllowedDegrees (graph k) := by
  refine ⟨N+1, ?_, family_degrees _⟩
  rw [site_order]
  omega

end Rings157
#print axioms Rings157.unbounded_orders
#print axioms TLMC157.oriented_edge_coverage
#print axioms Rings157.Octa.attachment

namespace Rings157
theorem family_properties (N : ℕ) :
    ∃ k : ℕ, N < Fintype.card (Site k) ∧ 4 ≤ Fintype.card (Site k) ∧
    AllowedDegrees (graph k) ∧
    (∀ D : Finset (Site k), D.card ≤ 2 → ∀ u v : Site k,
      u ∉ D → v ∉ D → Reach (@Adj k) D u v) ∧
    (∀ f ∈ faces k, f.Nodup ∧ (f.length = 3 ∨ f.length = 5)) ∧
    2 * (Fintype.card (Site k) + (faces k).length) = boundaryLength (faces k) + 4 := by
  refine ⟨N+1, ?_, ?_, family_degrees _, surviving_paths, ?_, sphere_count _ (by omega)⟩
  · rw [site_order]; omega
  · rw [site_order]; omega
  · exact fun f hf => ⟨every_generated_face_nodup _ f hf, full_face_lengths _ f hf⟩
end Rings157
#print axioms Rings157.family_properties

namespace Rings157

/-- Facial description of an orientable cellular embedding of Euler
characteristic two. Each vertex has one cyclic link. -/
structure SphereFaces {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] (F : List (List V)) : Prop where
  simple : ∀ f ∈ F, f.Nodup ∧ (f.length = 3 ∨ f.length = 5)
  unique : (faceDarts F).Nodup
  coverage : ∀ a b, (a,b) ∈ faceDarts F ↔ G.Adj a b
  rotation : ∀ v, ∃ p : Equiv.Perm {x // G.Adj v x},
    (∀ x y, (x.val,v,y.val) ∈ cornerFaceDarts F ↔ p x = y) ∧
    ∀ x y, p.SameCycle x y
  euler : 2 * (Fintype.card V + F.length) = boundaryLength F + 4

theorem spherical (k : ℕ) (hk : 0 < k) : SphereFaces (graph k) (faces k) := by
  refine ⟨fun f hf => ⟨every_generated_face_nodup _ f hf, full_face_lengths _ f hf⟩,
    darts_nodup k, fun a b => (dart_mem a b).trans (neighbors_iff a b), ?_, sphere_count k hk⟩
  intro v
  have he : (fun x => (graph k).Adj v x) = (fun x => x ∈ neighbors v) :=
    funext fun x => propext (neighbors_iff v x).symm
  change ∃ p : Equiv.Perm (Subtype (fun x => (graph k).Adj v x)), _
  rw [he]
  exact vertex_link v (darts_nodup k) dart_mem (no_reverse v)

theorem unbounded_spherical_family (N : ℕ) :
    ∃ k : ℕ, N < Fintype.card (Site k) ∧ 4 ≤ Fintype.card (Site k) ∧
      AllowedDegrees (graph k) ∧ SphereFaces (graph k) (faces k) ∧
      ∀ D : Finset (Site k), D.card ≤ 2 → ∀ u v : Site k,
        u ∉ D → v ∉ D → Reach (@Adj k) D u v := by
  refine ⟨N+1, ?_, ?_, family_degrees _, spherical _ (by omega), surviving_paths⟩
  · rw [site_order]; omega
  · rw [site_order]; omega
end Rings157
#print axioms Rings157.unbounded_spherical_family

namespace Rings157
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Combinatorial definition of a connected plane map via its facial walks.
Each dart occurs exactly once and the local successor at each vertex
is a single cycle. The Euler equation specifies genus zero. -/
structure PlaneMap (G : SimpleGraph V) (F : List (List V)) : Prop where
  connected : ∀ x y, Reach G.Adj ∅ x y
  nonemptyFaces : ∀ f ∈ F, f ≠ []
  unique : (faceDarts F).Nodup
  coverage : ∀ a b, (a,b) ∈ faceDarts F ↔ G.Adj a b
  link : ∀ v, ∃ p : Equiv.Perm {x // G.Adj v x},
    (∀ x y, (x.val,v,y.val) ∈ cornerFaceDarts F ↔ p x = y) ∧
    ∀ x y, p.SameCycle x y
  euler : 2 * (Fintype.card V + F.length) = boundaryLength F + 4

def ThreeConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ D : Finset V, D.card ≤ 2 →
    ∀ u v, u ∉ D → v ∉ D → Reach G.Adj D u v

theorem plane_of_sphere_faces {G : SimpleGraph V} {F : List (List V)}
    (h : SphereFaces G F) (hc : ThreeConnected G) : PlaneMap G F := by
  refine ⟨fun x y => hc.2 ∅ (by simp) x y (by simp) (by simp), ?_,
    h.unique, h.coverage, h.rotation, h.euler⟩
  intro f hf he
  have hl := (h.simple f hf).2
  simp [he] at hl

theorem conjecture157 (N : ℕ) :
    ∃ (k : ℕ) (G : SimpleGraph (Site k)) (F : List (List (Site k))),
      N < Fintype.card (Site k) ∧ ThreeConnected G ∧ PlaneMap G F ∧
      AllowedDegrees G ∧ ∀ f ∈ F, f.Nodup ∧ (f.length = 3 ∨ f.length = 5) := by
  obtain ⟨k,hN,h4,hd,hf,hr⟩ := unbounded_spherical_family N
  have hc : ThreeConnected (graph k) := by
    refine ⟨h4,?_⟩
    have eq : (graph k).Adj = @Adj k := funext fun a => funext fun b => propext (graph_iff a b)
    rw [eq]
    exact hr
  exact ⟨k,graph k,faces k,hN,hc,plane_of_sphere_faces hf hc,hd,hf.simple⟩
end Rings157
#print axioms Rings157.conjecture157
