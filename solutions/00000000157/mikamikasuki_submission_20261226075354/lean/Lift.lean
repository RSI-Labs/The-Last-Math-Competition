import Global
import Local

namespace Rings157

def deletedRow {k : ℕ} (D : Finset (Site k)) (i : Fin k) : Finset (Fin 12) :=
  (D.filter (fun v => v.1 = i)).image Prod.snd

@[simp] theorem mem_deletedRow {k : ℕ} (D : Finset (Site k)) (i : Fin k) (u : Fin 12) :
    u ∈ deletedRow D i ↔ (i,u) ∈ D := by
  simp [deletedRow, Finset.mem_image, Prod.exists]

theorem liftReach {k : ℕ} (D : Finset (Site k)) (i : Fin k) {a b : Fin 12}
    (h : Reach TLMC157.adjacent (deletedRow D i) a b) :
    Reach (@Adj k) D (i,a) (i,b) := by
  unfold Reach at h ⊢
  induction h with
  | refl => exact .refl
  | tail h e ih =>
    apply Relation.ReflTransGen.tail ih
    exact ⟨Or.inl ⟨rfl,e.1⟩, by simpa using e.2.1, by simpa using e.2.2⟩

theorem surviving_paths {k : ℕ} (D : Finset (Site k)) (hD : D.card ≤ 2) :
    ∀ u v : Site k, u ∉ D → v ∉ D → Reach (@Adj k) D u v := by
  apply global_survivors_connected_of_fibers D hD
  intro n hn
  let i : Fin k := ⟨n,hn⟩
  rintro ⟨j,a⟩ ⟨l,b⟩ hj ha hl hb
  have eji : j = i := Fin.ext hj
  have eli : l = i := Fin.ext hl
  subst j
  subst l
  have bound : (deletedRow D i).card ≤ 2 :=
    Finset.card_image_le.trans ((Finset.card_filter_le D _).trans hD)
  apply liftReach
  exact TLMC157.block_connected_after_two_deletions (deletedRow D i) bound
    a b (Set.mem_univ _) (by simpa using ha) (Set.mem_univ _) (by simpa using hb)

end Rings157
#print axioms Rings157.surviving_paths
