module

public import Digits
public import Grid
public import Table
public import Logic
public import Represent
public import Index
public import Arithmetic
public import Specialize
public import Bounded

@[expose] public section

namespace TLMC.P00000000103

/-- The free variable represents a program number by its power of two. -/
theorem witness {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    D (fun i : ℕ ↦ fun _ : Fin 1 ↦ 2 ^ i) (fun i ↦ ∃ k, f (Nat.pair i k) = 1) := by
  let e := fun i : ℕ ↦ fun _ : Fin 1 ↦ 2 ^ i
  have input : E e id := ⟨.var 0, fun _ ↦ rfl⟩
  have d : D e (fun i ↦ ∃ k t o : ℕ, Nat.pair i k = t ∧ o = 0 ∧ f t = o + 1) := by
    apply iex
    apply iex
    apply iex
    exact (pairing input.w.w.w idx.w.w idx.w).and
      (idx.zero.and (represent hf idx.w idx.succ))
  exact d.iff fun _ ↦ by simp

/-- No recursive decision procedure for the true sentences of all-prime Büchi arithmetic. -/
theorem undecidable : ¬ ComputablePred Theory := by
  intro ht
  obtain ⟨f, hf, he⟩ := bounded
  have hc := specialize _ (witness hf) ht
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨_, Computable.encode, he⟩ hc)

/-- One unary function symbol per prime, and a binary addition symbol. -/
inductive Symbol : ℕ → Type where
  | add : Symbol 2
  | vp (p : ℕ) (hp : p.Prime) : Symbol 1

def language : FirstOrder.Language := ⟨Symbol, fun _ ↦ Empty⟩

instance : language.Structure ℕ where
  funMap
    | Symbol.add, v => v 0 + v 1
    | Symbol.vp p _, v => val p (v 0)
  RelMap := fun r ↦ Empty.elim r

variable {n : ℕ}

/-- Mathlib appends new bound variables; the coded syntax prepends them. -/
def Term.translate : Term n → language.Term (Empty ⊕ Fin n)
  | var i => .var (.inr i.rev)
  | add a b => .func Symbol.add ![a.translate, b.translate]
  | vp p hp a => .func (Symbol.vp p hp) ![a.translate]

def Form.translate : {n : ℕ} → Form n → language.BoundedFormula Empty n
  | _, eq a b => .equal a.translate b.translate
  | _, neg a => a.translate.not
  | _, conj a b => a.translate ⊓ b.translate
  | _, ex a => a.translate.ex

lemma Term.correct (t : Term n) (v : Fin n → ℕ) :
    t.translate.realize (Sum.elim default v) = t.run (v ∘ Fin.rev) := by
  induction t with
  | var i => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | vp p _ a ha => exact congrArg (val p) ha

lemma Form.correct (a : Form n) (v : Fin n → ℕ) :
    a.translate.Realize default v ↔ a.holds (v ∘ Fin.rev) := by
  induction a with
  | eq a b =>
    change a.translate.realize (Sum.elim default v) = b.translate.realize (Sum.elim default v) ↔ _
    rw [Term.correct, Term.correct]
    rfl
  | neg _ h => exact not_congr (h v)
  | conj a b ha hb =>
    rw [translate, FirstOrder.Language.BoundedFormula.realize_inf]
    exact and_congr (ha v) (hb v)
  | ex a h =>
    rw [translate, FirstOrder.Language.BoundedFormula.realize_ex, holds]
    exact exists_congr fun x ↦ by rw [h, Fin.snoc_comp_rev]

/-- Gödel codes of sentences true in the all-primes structure. -/
def TrueSentences (m : ℕ) : Prop := ∃ a : Form 0, a.code = m ∧ (ℕ ⊨ a.translate)

lemma semantics : TrueSentences = Theory := by
  funext m
  apply propext
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  unfold FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize
  have he := a.correct (default : Fin 0 → ℕ)
  rw [Subsingleton.elim ((default : Fin 0 → ℕ) ∘ Fin.rev) Fin.elim0] at he
  convert he using 2

theorem main : ¬ ComputablePred TrueSentences := semantics.symm ▸ undecidable

#print axioms main

end TLMC.P00000000103
