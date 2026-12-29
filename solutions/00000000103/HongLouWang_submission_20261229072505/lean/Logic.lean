module

public import Digits

@[expose] public section

namespace TLMC.P00000000103

/-- Terms and formulas with `n` available variables, newest first. -/
inductive Term (n : ℕ) where
  | var (i : Fin n)
  | add (a b : Term n)
  | vp (p : ℕ) (hp : p.Prime) (a : Term n)

inductive Form : ℕ → Type where
  | eq {n} (a b : Term n) : Form n
  | neg {n} (a : Form n) : Form n
  | conj {n} (a b : Form n) : Form n
  | ex {n} (a : Form (n+1)) : Form n

variable {n : ℕ}

def Term.run (v : Fin n → ℕ) : Term n → ℕ
  | var i => v i
  | add a b => run v a + run v b
  | vp p _ a => val p (run v a)

def Form.holds : {n : ℕ} → Form n → (Fin n → ℕ) → Prop
  | _, eq a b, v => a.run v = b.run v
  | _, neg a, v => ¬a.holds v
  | _, conj a b, v => a.holds v ∧ b.holds v
  | _, ex a, v => ∃ x : ℕ, a.holds (Fin.cons x v)

open Nat (pair)

def Term.code : Term n → ℕ
  | var i => pair 0 i
  | add a b => pair 1 (pair a.code b.code)
  | vp p _ a => pair 2 (pair p a.code)

def Form.code : {n : ℕ} → Form n → ℕ
  | _, eq a b => pair 0 (pair a.code b.code)
  | _, neg a => pair 1 a.code
  | _, conj a b => pair 2 (pair a.code b.code)
  | _, ex a => pair 3 a.code

lemma Term.inj {a b : Term n} (h : a.code = b.code) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [code, Nat.pair_eq_pair] <;> grind

lemma Form.inj {a b : Form n} (h : a.code = b.code) : a = b := by
  induction a <;> cases b <;> simp_all [code, Nat.pair_eq_pair] <;> grind [Term.inj]

def Theory (m : ℕ) : Prop := ∃ a : Form 0, a.code = m ∧ a.holds Fin.elim0

lemma true_code (a : Form 0) : Theory a.code ↔ a.holds Fin.elim0 :=
  ⟨fun ⟨_, h, ha⟩ ↦ Form.inj h ▸ ha, fun ha ↦ ⟨a, rfl, ha⟩⟩

/- Contexts can be parametrized by any type. Extending one prepends a variable. -/
variable {α : Type} {e : α → Fin n → ℕ}

def extend (e : α → Fin n → ℕ) (g : ℕ → ℕ) (a : α × ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (g a.2) (e a.1)

def T (e : α → Fin n → ℕ) (x : α → ℕ) := ∃ a : Term n, ∀ r, a.run (e r) = x r

def D (e : α → Fin n → ℕ) (P : α → Prop) := ∃ a : Form n, ∀ r, a.holds (e r) ↔ P r

def E (e : α → Fin n → ℕ) (x : α → ℕ) := T e fun r ↦ 2 ^ x r

def Term.shift : Term n → Term (n+1)
  | var i => var i.succ
  | add a b => add a.shift b.shift
  | vp p h a => vp p h a.shift

lemma Term.shift_run (a : Term n) (v : Fin n → ℕ) (x : ℕ) :
    a.shift.run (Fin.cons x v) = a.run v := by
  induction a <;> simp [shift, run, *]

variable {x y : α → ℕ} {P Q : α → Prop} {g : ℕ → ℕ}

lemma T.w (h : T e x) : T (extend e g) (fun r ↦ x r.1) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a.shift, fun r ↦ (a.shift_run _ _).trans (ha r.1)⟩

lemma E.w (h : E e x) : E (extend e g) (fun r ↦ x r.1) := T.w h

lemma topT : T (extend e g) (fun r ↦ g r.2) := ⟨.var 0, fun _ ↦ rfl⟩
lemma here : T (extend e id) Prod.snd := topT
lemma idx : E (extend e (fun i ↦ 2 ^ i)) Prod.snd := topT

lemma T.add (h : T e x) (k : T e y) : T e (fun r ↦ x r + y r) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨.add a b, fun r ↦ congrArg₂ (· + ·) (ha r) (hb r)⟩

lemma T.vp {p : ℕ} (hp : p.Prime) (h : T e x) : T e (fun r ↦ val p (x r)) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨.vp p hp a, fun r ↦ congrArg (val p) (ha r)⟩

lemma T.eq (h : T e x) (k : T e y) : D e (fun r ↦ x r = y r) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨.eq a b, fun r ↦ by simp [Form.holds, ha, hb]⟩

lemma D.iff (h : D e P) (f : ∀ r, P r ↔ Q r) : D e Q := funext (fun r ↦ propext (f r)) ▸ h

lemma D.neg (h : D e P) : D e (fun r ↦ ¬P r) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨.neg a, fun r ↦ not_congr (ha r)⟩

lemma D.and (h : D e P) (k : D e Q) : D e (fun r ↦ P r ∧ Q r) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨.conj a b, fun r ↦ and_congr (ha r) (hb r)⟩

lemma D.or (h : D e P) (k : D e Q) : D e (fun r ↦ P r ∨ Q r) :=
  (h.neg.and k.neg).neg.iff fun _ ↦ by tauto

lemma D.imp (h : D e P) (k : D e Q) : D e (fun r ↦ P r → Q r) :=
  (h.neg.or k).iff fun _ ↦ by tauto

lemma dex {R : α → ℕ → Prop} (h : D (extend e id) (fun r ↦ R r.1 r.2)) :
    D e (fun r ↦ ∃ i, R r i) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨.ex a, fun r ↦ exists_congr fun i ↦ ha (r,i)⟩

lemma dall {R : α → ℕ → Prop} (h : D (extend e id) (fun r ↦ R r.1 r.2)) :
    D e (fun r ↦ ∀ i, R r i) :=
  (dex (R := fun r i ↦ ¬R r i) h.neg).neg.iff fun _ ↦ by simp

lemma T.le (h : T e x) (k : T e y) : D e (fun r ↦ x r ≤ y r) := by
  simp_rw [le_iff_exists_add]
  apply dex
  exact k.w.eq (h.w.add here)

lemma T.lt (h : T e x) (k : T e y) : D e (fun r ↦ x r < y r) :=
  (k.le h).neg.iff fun _ ↦ not_le

lemma T.zero (h : T e x) : D e (fun r ↦ x r = 0) :=
  ((h.add h).eq h).iff fun _ ↦ by omega

lemma T.pos (h : T e x) : D e (fun r ↦ 0 < x r) := h.zero.neg.iff fun _ ↦ by omega

lemma T.power {p : ℕ} (hp : p.Prime) (h : T e x) : D e (fun r ↦ ∃ i : ℕ, x r = p ^ i) :=
  (h.pos.and ((h.vp hp).eq h)).iff fun r ↦ (isPow_iff hp (x r)).symm

end TLMC.P00000000103
