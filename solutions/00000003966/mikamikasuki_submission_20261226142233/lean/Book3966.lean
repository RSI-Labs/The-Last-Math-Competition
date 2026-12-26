import Mathlib.Tactic

namespace Book3966

abbrev Edge := {p : Fin 5 × Fin 5 // p.1 < p.2}

instance : DecidablePred (fun p : Fin 5 × Fin 5 => p.1 < p.2) := fun p => inferInstance
instance : Fintype Edge :=
  Fintype.subtype (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2)
    (by intro p; simp)

def e13 : Edge := ⟨(0, 2), by decide⟩
def e24 : Edge := ⟨(1, 3), by decide⟩
def e35 : Edge := ⟨(2, 4), by decide⟩
def e14 : Edge := ⟨(0, 3), by decide⟩
def e25 : Edge := ⟨(1, 4), by decide⟩

def Crosses (e f : Edge) : Prop :=
  (e.1.1 < f.1.1 ∧ f.1.1 < e.1.2 ∧ e.1.2 < f.1.2) ∨
  (f.1.1 < e.1.1 ∧ e.1.1 < f.1.2 ∧ f.1.2 < e.1.2)

instance (e f : Edge) : Decidable (Crosses e f) := by
  unfold Crosses
  infer_instance

def IsBookEmbedding (k : ℕ) (page : Edge → Fin k) : Prop :=
  ∀ e f, Crosses e f → page e ≠ page f

def page3 (e : Edge) : Fin 3 :=
  if e.1 = (1, 3) ∨ e.1 = (1, 4) then 1 else
  if e.1 = (2, 4) then 2 else 0

theorem k5_has_three_page_embedding : IsBookEmbedding 3 page3 := by
  intro e f hcross
  fin_cases e <;> fin_cases f <;> simp_all [Crosses, page3]

private theorem same_of_two_different (a b c : Fin 2)
    (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

theorem no_two_page_embedding : ¬ ∃ page : Edge → Fin 2, IsBookEmbedding 2 page := by
  classical
  rintro ⟨page, hpage⟩
  have h₁ : page e13 ≠ page e24 := hpage e13 e24 (by decide)
  have h₂ : page e24 ≠ page e35 := hpage e24 e35 (by decide)
  have h₃ : page e35 ≠ page e14 := hpage e35 e14 (by decide)
  have h₄ : page e14 ≠ page e25 := hpage e14 e25 (by decide)
  have h₅ : page e25 ≠ page e13 := hpage e25 e13 (by decide)
  have h₁₃ : page e13 = page e35 := same_of_two_different _ _ _ h₁ h₂
  have h₃₅ : page e35 = page e25 := same_of_two_different _ _ _ h₃ h₄
  exact h₅ (h₁₃.trans h₃₅).symm

theorem k5_book_thickness_eq_three :
    (∃ page : Edge → Fin 3, IsBookEmbedding 3 page) ∧
    ¬ ∃ page : Edge → Fin 2, IsBookEmbedding 2 page :=
  ⟨⟨page3, k5_has_three_page_embedding⟩, no_two_page_embedding⟩

end Book3966
