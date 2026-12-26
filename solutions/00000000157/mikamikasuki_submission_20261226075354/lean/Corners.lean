import Darts

namespace Rings157

variable {V W : Type}

def corners (L : List V) : List (V × V × V) :=
  L.zip ((L.rotate 1).zip (L.rotate 2))

def cornerFirstDarts (C : List (V × V × V)) : List (V × V) :=
  C.map fun c => (c.1, c.2.1)

def cornerLastDarts (C : List (V × V × V)) : List (V × V) :=
  C.map fun c => (c.2.1, c.2.2)

def cornerFaceDarts (F : List (List V)) : List (V × V × V) :=
  F.flatMap corners

theorem projections (L M N : List V) (h : L.length = M.length) (g : M.length = N.length) :
    cornerFirstDarts (L.zip (M.zip N)) = L.zip M ∧
    cornerLastDarts (L.zip (M.zip N)) = M.zip N := by
  induction L generalizing M N with
  | nil => simp_all [cornerFirstDarts,cornerLastDarts]; exact Or.inr (List.length_eq_zero_iff.mp h.symm)
  | cons a l ih =>
    cases M with
    | nil => simp at h
    | cons b m =>
      cases N with
      | nil => simp at g
      | cons c n =>
        have e := ih m n (by simpa using h) (by simpa using g)
        unfold cornerFirstDarts cornerLastDarts at *
        simp [e.1,e.2]

theorem corner_projections (L : List V) :
    cornerFirstDarts (corners L) = boundaryDarts L ∧
    (cornerLastDarts (corners L)).Perm (boundaryDarts L) := by
  have e := projections L (L.rotate 1) (L.rotate 2) (by simp) (by simp)
  refine ⟨e.1, ?_⟩
  rw [corners, e.2]
  have r := List.rotate_perm (boundaryDarts L) 1
  unfold boundaryDarts List.zip at *
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate] at r
  exact r

theorem face_projections (F : List (List V)) :
    cornerFirstDarts (cornerFaceDarts F) = faceDarts F ∧
    (cornerLastDarts (cornerFaceDarts F)).Perm (faceDarts F) := by
  induction F with
  | nil => exact ⟨rfl, .nil⟩
  | cons l f ih =>
    have e := corner_projections l
    unfold cornerFirstDarts cornerLastDarts cornerFaceDarts faceDarts at *
    simp only [List.flatMap_cons,List.map_append]
    exact ⟨congrArg₂ List.append e.1 ih.1, e.2.append ih.2⟩

theorem unique_turns (F : List (List V)) (h : (faceDarts F).Nodup)
    (a b : V) (hab : (a,b) ∈ faceDarts F) :
    (∃! z, (a,b,z) ∈ cornerFaceDarts F) ∧ (∃! z, (z,a,b) ∈ cornerFaceDarts F) := by
  obtain ⟨hp,hq⟩ := face_projections F
  have h₁ : (cornerFirstDarts (cornerFaceDarts F)).Nodup := hp.symm ▸ h
  have h₂ := hq.nodup_iff.mpr h
  have p : (a,b) ∈ cornerFirstDarts (cornerFaceDarts F) := hp.symm ▸ hab
  have q := hq.mem_iff.mpr hab
  constructor
  · obtain ⟨⟨x,y,z⟩, hz, he⟩ := List.mem_map.mp p
    change (x,y) = (a,b) at he
    cases he
    refine ⟨z,hz,fun w hw => ?_⟩
    exact congrArg (fun t => t.2.2) (List.inj_on_of_nodup_map h₁ hw hz rfl)
  · obtain ⟨⟨z,x,y⟩, hz, he⟩ := List.mem_map.mp q
    change (x,y) = (a,b) at he
    cases he
    refine ⟨z,hz,fun w hw => ?_⟩
    exact congrArg Prod.fst (List.inj_on_of_nodup_map h₂ hw hz rfl)
end Rings157
#print axioms Rings157.unique_turns
