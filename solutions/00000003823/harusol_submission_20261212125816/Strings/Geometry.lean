import Std

/-!
  The standard combinatorial definition of the type A₃ string cone,
  following Gleizer–Postnikov, Definition 5.1 and Corollary 5.8.
  Wires are named by their upper endpoints. Coordinates are in word order.
-/
namespace Strings

inductive Letter where
  | s1 | s2 | s3
  deriving DecidableEq, Repr
open Letter

abbrev Word := List Letter
def w₁ : Word := [s1,s2,s1,s3,s2,s1]
def w₂ : Word := [s1,s2,s3,s2,s1,s2]

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def topRow : Row := ⟨1,2,3,4⟩
def longest : Row := ⟨4,3,2,1⟩

def Row.swap (r : Row) : Letter → Row
  | s1 => ⟨r.b,r.a,r.c,r.d⟩
  | s2 => ⟨r.a,r.c,r.b,r.d⟩
  | s3 => ⟨r.a,r.b,r.d,r.c⟩

def perm (w : Word) := w.foldl Row.swap topRow

def ReducedLongest (w : Word) : Prop :=
  perm w = longest ∧ ∀ v : Word, perm v = longest → w.length ≤ v.length

private def inv (i j : Nat) : Nat := if i > j then 1 else 0

def Row.inversions (r : Row) :=
  inv r.a r.b + inv r.a r.c + inv r.a r.d + inv r.b r.c + inv r.b r.d + inv r.c r.d

theorem inversion_step (r : Row) (s : Letter) :
    (r.swap s).inversions ≤ r.inversions + 1 := by
  have small (i j : Nat) : inv i j ≤ 1 := by unfold inv; split <;> decide
  have := small r.b r.a
  have := small r.c r.b
  have := small r.d r.c
  cases s <;> simp only [Row.inversions, Row.swap] <;> omega

theorem inversion_bound (w : Word) (r : Row) :
    (w.foldl Row.swap r).inversions ≤ r.inversions + w.length := by
  induction w generalizing r with
  | nil => simp
  | cons s v ih =>
    have := inversion_step r s
    specialize ih (r.swap s)
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem minimal (v : Word) (h : perm v = longest) : 6 ≤ v.length := by
  have hv := inversion_bound v topRow
  change (perm v).inversions ≤ topRow.inversions + v.length at hv
  rw [h] at hv
  change 6 ≤ 0 + v.length at hv
  omega

theorem reduced₁ : ReducedLongest w₁ := ⟨rfl, minimal⟩
theorem reduced₂ : ReducedLongest w₂ := ⟨rfl, minimal⟩

/-- Each crossing is specified by the two wire names immediately before swapping. -/
def Row.pair (r : Row) : Letter → Nat × Nat
  | s1 => (r.a,r.b)
  | s2 => (r.b,r.c)
  | s3 => (r.c,r.d)

def crossings (r : Row) : Word → List (Nat × Nat)
  | [] => []
  | s :: rest => r.pair s :: crossings (r.swap s) rest

/-- The two words each index the six unordered pairs once, in increasing wire order. -/
def allPairs : List (Nat × Nat) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pairIndex (w : Word) : Prop :=
  (crossings topRow w).Nodup ∧
    ∀ p, p ∈ crossings topRow w ↔ p ∈ allPairs

theorem pairIndex₁ : pairIndex w₁ := by
  refine ⟨by decide, ?_⟩
  intro p
  simp [crossings,w₁,Row.pair,Row.swap,topRow,allPairs]
  <;> grind

theorem pairIndex₂ : pairIndex w₂ := by
  refine ⟨by decide, ?_⟩
  intro p
  simp [crossings,w₂,Row.pair,Row.swap,topRow,allPairs]
  <;> grind

structure Diagram where
  nodes : List (Nat × Nat)
  downward : List Nat
  source : Nat
  target : Nat
  deriving Repr

/-- The cut s orients wires with lower endpoints 1,...,s downwards, the rest
    upwards. Start at L_(s+1) and finish at L_s. Only s = 1, 2, 3 will be used. -/
def diagram (w : Word) (s : Nat) : Diagram :=
  let p := perm w
  let bottom := [p.a,p.b,p.c,p.d]
  ⟨crossings topRow w, bottom.take s, bottom[s]?.getD 0, bottom[s-1]?.getD 0⟩

/-- A horizontal strip immediately below the first 'level' crossings.
    Subdividing edges at unrelated levels only inserts forced straight moves. -/
structure State where
  wire : Nat
  level : Nat
  deriving DecidableEq, Repr

/-- Zero-based crossing index and sign. True means the wire name increases. -/
abbrev Form := List (Nat × Bool)
abbrev Edge := Form × State

namespace Diagram

def down (D : Diagram) (i : Nat) := D.downward.contains i

def start (D : Diagram) : State := ⟨D.source, D.nodes.length⟩

def finish (D : Diagram) (q : State) : Bool :=
  q.wire == D.target && q.level == D.nodes.length && D.down q.wire

/-- Figure 8 in GP prohibits straight travel on wire i in exactly these cases. -/
def forbidden (D : Diagram) (i j : Nat) : Bool :=
  (!D.down i && !D.down j && i < j) || (D.down i && D.down j && i > j)

def leave (D : Diagram) (k wire : Nat) : State :=
  ⟨wire, if D.down wire then k+1 else k⟩

def meeting (D : Diagram) (k i j : Nat) : List Edge :=
  let turn : Edge := ([(k, decide (i < j))], D.leave k j)
  if D.forbidden i j then [turn] else [turn, ([], D.leave k i)]

def moves (D : Diagram) (q : State) : List Edge :=
  let i := q.wire
  if !D.down i && q.level == 0 then [] else
  let k := if D.down i then q.level else q.level - 1
  match D.nodes[k]? with
  | none => []
  | some (a,b) =>
    if i == a then D.meeting k i b else
    if i == b then D.meeting k i a else [([],D.leave k i)]

/-- All finite rigorous paths ending at the designated lower endpoint, recorded
    by the list of signed turns of GP (5.1). There is no depth bound here. -/
inductive Path (D : Diagram) : State → Form → Prop where
  | done {q} : D.finish q = true → Path D q []
  | step {q t p} {r : State} :
      (t,r) ∈ D.moves q → Path D r p → Path D q (t ++ p)

/-- Finite expansion of the path tree. -/
def forms (D : Diagram) : Nat → State → List Form
  | 0, _ => []
  | k+1, q =>
      (if D.finish q then [[]] else []) ++
      (D.moves q).flatMap fun e => (D.forms k e.2).map (e.1 ++ ·)

/-- Successful only when expansion stops *before* running out of depth
    on every branch, including those not ending at the target. -/
def complete (D : Diagram) : Nat → State → Bool
  | 0, _ => false
  | k+1, q => (D.moves q).all fun e => D.complete k e.2

theorem forms_spec (D : Diagram) (k : Nat) (q : State) (h : D.complete k q = true)
    (p : Form) : D.Path q p ↔ p ∈ D.forms k q := by
  induction k generalizing q p with
  | zero => contradiction
  | succ k ih =>
    rw [complete, List.all_eq_true] at h
    rw [forms, List.mem_append, List.mem_flatMap]
    constructor
    · intro hp
      cases hp with
      | done hq => left; simp [hq]
      | @step q' t p' r he rest =>
        exact .inr ⟨(t,r), he, List.mem_map.mpr ⟨p', (ih r (h (t,r) he) p').mp rest, rfl⟩⟩
    · rintro (hp | ⟨⟨t,r⟩, he, hmem⟩)
      · split at hp
        · simp only [List.mem_singleton] at hp
          subst p
          exact .done (by assumption)
        · contradiction
      · obtain ⟨p', hpath, rfl⟩ := List.mem_map.mp hmem
        exact .step he ((ih r (h (t,r) he) p').mpr hpath)
end Diagram

def cuts : List Nat := [1,2,3]

def Rigorous (w : Word) (p : Form) : Prop :=
  ∃ s ∈ cuts, (diagram w s).Path (diagram w s).start p

def rows (w : Word) (k : Nat) : List Form :=
  cuts.flatMap fun s => (diagram w s).forms k (diagram w s).start

def exhaustive (w : Word) (k : Nat) : Bool :=
  cuts.all fun s => (diagram w s).complete k (diagram w s).start

theorem rows_spec (w : Word) (k : Nat) (h : exhaustive w k = true) (p : Form) :
    Rigorous w p ↔ p ∈ rows w k := by
  rw [exhaustive, List.all_eq_true] at h
  rw [Rigorous, rows, List.mem_flatMap]
  exact exists_congr fun s => and_congr_right fun hs =>
    (diagram w s).forms_spec k _ (h s hs) p

def forms₁ : List Form :=
  [[(5,true)], [(4,true),(5,false)], [(2,true)], [(3,true),(4,false)],
   [(1,true),(2,false)], [(0,true)]]

def forms₂ : List Form :=
  [[(5,false),(4,true)], [(3,true)], [(5,true)], [(2,true),(3,false),(5,false)],
   [(1,true),(3,true),(4,false)], [(1,true),(5,false)], [(0,true)]]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem paths₁ (p : Form) : Rigorous w₁ p ↔ p ∈ forms₁ := by
  have hc : exhaustive w₁ 20 = true := by decide
  have he : rows w₁ 20 = forms₁ := by decide
  rw [rows_spec w₁ 20 hc, he]

theorem paths₂ (p : Form) : Rigorous w₂ p ↔ p ∈ forms₂ := by
  have hc : exhaustive w₂ 20 = true := by decide
  have he : rows w₂ 20 = forms₂ := by decide
  rw [rows_spec w₂ 20 hc, he]

end Strings
