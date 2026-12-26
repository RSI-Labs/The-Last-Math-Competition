import Components685
import Mathlib.Tactic.FinCases

namespace Medial685

theorem flip_involutive (f : Flag) : flip (flip f) = f := by
  cases f
  simp [flip]

theorem switchFace_involutive (f : Flag) : switchFace (switchFace f) = f := by
  have hthird : ∀ i j : Fin 3, i ≠ j → third i (third i j) = j := by decide
  cases f with
  | mk point edge normal ne =>
    simp only [switchFace, Flag.mk.injEq]
    exact ⟨trivial, trivial, hthird edge normal ne⟩

theorem switchEdge_involutive (f : Flag) : switchEdge (switchEdge f) = f := by
  have hthird : ∀ i j : Fin 3, i ≠ j → third (third i j) j = i := by decide
  cases f with
  | mk point edge normal ne =>
    simp only [switchEdge, Flag.mk.injEq]
    exact ⟨trivial, hthird edge normal ne, trivial⟩

theorem opposite_involutive (f : Flag) : opposite (opposite f) = f := by
  change switchFace (flip (switchFace (flip f))) = f
  rw [opposite_comm (flip f), flip_involutive, switchFace_involutive]

theorem flip_fixedPoint_free (f : Flag) : flip f ≠ f := by
  intro h
  have hp := congrArg (fun g : Flag => g.point f.edge) h
  simp [flip] at hp

theorem switchFace_fixedPoint_free (f : Flag) : switchFace f ≠ f := by
  intro h
  have hn := congrArg Flag.normal h
  simp only [switchFace] at hn
  exact (third_ne f.edge f.normal f.ne).2 hn

theorem switchEdge_fixedPoint_free (f : Flag) : switchEdge f ≠ f := by
  intro h
  have he := congrArg Flag.edge h
  simp only [switchEdge] at he
  exact (third_ne f.edge f.normal f.ne).1 he

theorem opposite_fixedPoint_free (f : Flag) : opposite f ≠ f := by
  intro h
  have hp := congrArg (fun g : Flag => g.point f.edge) h
  simp [opposite, flip, switchFace] at hp

private theorem flip_point_edge (f : Flag) : (flip f).point f.edge = !(f.point f.edge) := by
  simp [flip]

private theorem switchFace_point (f : Flag) : (switchFace f).point = f.point := rfl

private theorem flip_switchFace_normal (f : Flag) : (opposite f).normal = third f.edge f.normal := rfl

/-- The four endpoint/face flags around a crossing are pairwise distinct. -/
theorem crossing_flags_distinct (f : Flag) :
    f ≠ flip f ∧ f ≠ switchFace f ∧ f ≠ opposite f ∧
    flip f ≠ switchFace f ∧ flip f ≠ opposite f ∧
    switchFace f ≠ opposite f := by
  constructor
  · exact Ne.symm (flip_fixedPoint_free f)
  constructor
  · exact Ne.symm (switchFace_fixedPoint_free f)
  constructor
  · exact Ne.symm (opposite_fixedPoint_free f)
  constructor
  · intro h
    have hp := congrArg (fun g : Flag => g.point f.edge) h
    rw [flip_point_edge, switchFace_point] at hp
    cases hf : f.point f.edge <;> simp [hf] at hp
  constructor
  · intro h
    have hn := congrArg Flag.normal h
    have hnormal : (flip f).normal = f.normal := rfl
    rw [hnormal, flip_switchFace_normal] at hn
    exact (third_ne f.edge f.normal f.ne).2 hn.symm
  · intro h
    have hp := congrArg (fun g : Flag => g.point f.edge) h
    simp [opposite, flip, switchFace] at hp

end Medial685
