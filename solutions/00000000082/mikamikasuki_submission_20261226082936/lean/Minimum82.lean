import Deck82
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

namespace Length82
variable {X Γ : Type*} [MetricSpace X]

theorem iter_dist {f : X → X} (hf : Isometry f) (n : ℕ) (x y : X) :
    dist (f^[n] x) (f^[n] y) = dist x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf.dist_eq, ih]

theorem orbit_bound {f : X → X} (hf : Isometry f) (y : X) (n : ℕ) :
    dist y (f^[n] y) ≤ n * dist y (f y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := dist_triangle y (f^[n] y) (f^[n+1] y)
    rw [Function.iterate_succ_apply, iter_dist hf n] at h
    rw [Function.iterate_succ_apply]
    push_cast
    linarith

theorem axis_minimum {f : X → X} (hf : Isometry f) (x : X) (L : ℝ)
    (hx : ∀ n : ℕ, dist x (f^[n] x) = n * L) (y : X) :
    L ≤ dist y (f y) := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * dist x y / (L - dist y (f y)))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  have h₁ := dist_triangle x y (f^[n] x)
  have h₂ := dist_triangle y (f^[n] y) (f^[n] x)
  rw [hx] at h₁
  rw [iter_dist hf n, dist_comm y x] at h₂
  linarith [orbit_bound hf y n]

theorem axis_length [SMul Γ X] (g : Γ) (hg : Isometry (fun z : X => g • z))
    (x : X) (L : ℝ) (hx : ∀ n : ℕ, dist x ((fun z : X => g • z)^[n] x) = n * L) :
    displacement X g = L := by
  have : Nonempty X := ⟨x⟩
  apply le_antisymm
  · have h : dist x (g • x) = L := by simpa using hx 1
    exact (ciInf_le (show BddBelow (Set.range fun z : X => dist z (g • z)) from
      ⟨0,by rintro _ ⟨z,rfl⟩; exact dist_nonneg⟩) x).trans h.le
  · exact le_ciInf (axis_minimum hg x L hx)

end Length82
#print axioms Length82.axis_length
