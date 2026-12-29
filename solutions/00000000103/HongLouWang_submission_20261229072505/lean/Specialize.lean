module

public import Logic

@[expose] public section

namespace TLMC.P00000000103

/-- The newest variable is the least positive number. -/
private lemma oneDefined : D id (fun v : Fin 2 → ℕ ↦ v 0 = 1) := by
  have y : T id (fun v : Fin 2 → ℕ ↦ v 0) := ⟨.var 0, fun _ ↦ rfl⟩
  have least : D id (fun v : Fin 2 → ℕ ↦ ∀ z : ℕ, 0 < z → v 0 ≤ z) := by
    apply dall
    exact here.pos.imp (y.w.le here)
  exact (y.pos.and least).iff fun v ↦
    ⟨fun ⟨h, l⟩ ↦ le_antisymm (l 1 Nat.one_pos) h,
      fun h ↦ by rw [h]; exact ⟨Nat.one_pos, fun _ hz ↦ hz⟩⟩

private def doubled : ℕ → Term 2
  | 0 => .var 0
  | i + 1 => .add (doubled i) (doubled i)

private lemma doubled_run (i : ℕ) (v : Fin 2 → ℕ) :
    (doubled i).run v = 2 ^ i * v 0 := by
  induction i with
  | zero => simp [doubled, Term.run]
  | succ i ih => rw [doubled, Term.run, ih, pow_succ', mul_assoc, two_mul]

private lemma doubled_code : Primrec fun i ↦ (doubled i).code := by
  have step : Primrec₂ (fun _ x : ℕ ↦ Nat.pair 1 (Nat.pair x x)) :=
    .mk (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp Primrec.snd Primrec.snd))
  apply (Primrec.nat_rec₁ (doubled 0).code step).of_eq
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun x ↦ Nat.pair 1 (Nat.pair x x)) ih

/-- Bind x, using a local witness y = 1 to require x = 2^i before testing a(x). -/
private def specializeSentence (one : Form 2) (a : Form 1) (i : ℕ) : Form 0 :=
  .ex (.conj (.ex (.conj one (.eq (.var 1) (doubled i)))) a)

private lemma specializeCode (one : Form 2) (a : Form 1) :
    Primrec fun i ↦ (specializeSentence one a i).code := by
  simp only [specializeSentence, Form.code, Term.code]
  repeat' first | exact doubled_code | apply Primrec.const | apply Primrec₂.natPair.comp

theorem specialize (P : ℕ → Prop) (h : D (fun i : ℕ ↦ fun _ : Fin 1 ↦ 2 ^ i) P)
    (ht : ComputablePred Theory) : ComputablePred P := by
  obtain ⟨one, hone⟩ := oneDefined
  obtain ⟨a, ha⟩ := h
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, (specializeCode one a).to_comp, fun i ↦ ?_⟩ ht
  have hv (x : ℕ) : Fin.cons x (Fin.elim0 : Fin 0 → ℕ) = (fun _ : Fin 1 ↦ x) := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  simp only [id_eq] at hone
  simp only [true_code, specializeSentence, Form.holds, hone, Term.run, doubled_run,
    Fin.cons_zero, Fin.cons_one, exists_eq_left, mul_one, hv, ha]

end TLMC.P00000000103
