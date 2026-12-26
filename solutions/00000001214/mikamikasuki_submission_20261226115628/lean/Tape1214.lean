import Mathlib.Tactic.DeriveEncodable
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic

namespace Tape1214

inductive Action where
  | left (a : ℕ)
  | right (b : ℕ)
  | both (a b : ℕ)
  deriving DecidableEq, Repr, Encodable

structure Transition where
  src : ℕ
  action : Action
  dst : ℕ
  deriving DecidableEq, Repr, Encodable

structure Machine where
  start : ℕ
  finals : List ℕ
  transitions : List Transition
  deriving DecidableEq, Repr, Encodable

structure Config where
  state : ℕ
  left : List ℕ
  right : List ℕ
  deriving DecidableEq, Repr, Encodable

def Action.consume : Action → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | .left a, x :: xs, ys => if x = a then some (xs, ys) else none
  | .right b, xs, y :: ys => if y = b then some (xs, ys) else none
  | .both a b, x :: xs, y :: ys =>
      if x = a ∧ y = b then some (xs, ys) else none
  | .left _, [], _ => none
  | .right _, _, [] => none
  | .both _ _, [], _ => none
  | .both _ _, _, [] => none

def next (m : Machine) (c : Config) : List Config :=
  m.transitions.filterMap fun t =>
    if t.src = c.state then
      (t.action.consume c.left c.right).map fun p =>
        ⟨t.dst, p.1, p.2⟩
    else none

def accepting (m : Machine) (c : Config) : Bool :=
  c.left.isEmpty && c.right.isEmpty && m.finals.contains c.state

def acceptsFuel (m : Machine) : Config → ℕ → Bool
  | c, 0 => accepting m c
  | c, fuel + 1 => accepting m c || (next m c).any (fun c' => acceptsFuel m c' fuel)

def accepts (m : Machine) (xs ys : List ℕ) : Bool :=
  acceptsFuel m ⟨m.start, xs, ys⟩ (xs.length + ys.length)

inductive Run (m : Machine) : Config → Prop where
  | accept {q : ℕ} : q ∈ m.finals → Run m ⟨q, [], []⟩
  | step {c c' : Config} : c' ∈ next m c → Run m c' → Run m c

def weight (c : Config) : ℕ := c.left.length + c.right.length

lemma consume_weight_lt {a : Action} {xs ys xs' ys'}
    (h : a.consume xs ys = some (xs', ys')) :
    xs'.length + ys'.length < xs.length + ys.length := by
  cases a <;> cases xs <;> cases ys <;>
    simp_all [Action.consume]; omega

lemma next_weight_lt {m : Machine} {c c' : Config} (h : c' ∈ next m c) :
    weight c' < weight c := by
  simp only [next, List.mem_filterMap] at h
  obtain ⟨t, ht, hmap⟩ := h
  by_cases hs : t.src = c.state
  · simp [hs] at hmap
    rcases hmap with ⟨xs', ys', hc, hcfg⟩
    cases c' with
    | mk q xs ys =>
      simp only [Config.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, rfl⟩
      exact consume_weight_lt hc
  · simp [hs] at hmap

def acceptingProp (m : Machine) (c : Config) : Prop :=
  c.left = [] ∧ c.right = [] ∧ c.state ∈ m.finals

lemma accepting_iff (m : Machine) (c : Config) :
    accepting m c = true ↔ acceptingProp m c := by
  simp [accepting, acceptingProp, and_assoc]

lemma run_empty_iff {m : Machine} {c : Config} (hl : c.left = []) (hr : c.right = []) :
    Run m c ↔ c.state ∈ m.finals := by
  constructor
  · intro h
    cases h with
    | accept hf => simpa using hf
    | step hs _ =>
        have hw := next_weight_lt hs
        simp [weight,hl,hr] at hw
  · intro hf
    cases c with
    | mk q xs ys =>
      simp only at hl hr; subst xs
      subst ys
      exact Run.accept hf

theorem acceptsFuel_correct (m : Machine) (c : Config) (fuel : ℕ)
    (hb : weight c ≤ fuel) :
    acceptsFuel m c fuel = true ↔ Run m c := by
  induction fuel generalizing c with
  | zero =>
      have hw : weight c = 0 := by omega
      have hl : c.left = [] := List.length_eq_zero_iff.mp (by dsimp [weight] at hw; omega)
      have hr : c.right = [] := List.length_eq_zero_iff.mp (by dsimp [weight] at hw; omega)
      rw [acceptsFuel, accepting_iff]
      simp [acceptingProp, hl, hr, run_empty_iff hl hr]
  | succ fuel ih =>
      rw [acceptsFuel, Bool.or_eq_true, List.any_eq_true]
      constructor
      · rintro (ha | ⟨c', hc', hchild⟩)
        · rw [accepting_iff] at ha
          rcases ha with ⟨hl, hr, hf⟩
          exact (run_empty_iff hl hr).2 hf
        · have hweight := next_weight_lt hc'
          have hb' : weight c' ≤ fuel := by omega
          exact Run.step hc' ((ih c' hb').mp hchild)
      · intro hr
        cases hr with
        | accept hf =>
            simp [accepting, hf]
        | step hc' hr' =>
            rename_i c'
            right
            refine ⟨c', hc', ?_⟩
            have hweight := next_weight_lt hc'
            have hb' : weight c' ≤ fuel := by omega
            exact (ih c' hb').mpr hr'

theorem accepts_iff_run (m : Machine) (xs ys : List ℕ) :
    accepts m xs ys = true ↔ Run m ⟨m.start, xs, ys⟩ := by
  unfold accepts
  exact acceptsFuel_correct m _ _ (by simp [weight])

end Tape1214
