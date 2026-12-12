import Strings.Paths

/-!
# Direct Kashiwara string parameters for A₃

We use the marginally large tableaux model of B(∞), with the far eastern
reading and the raising operator of H. Lee, Nagoya Math. J. 188 (2007),
§2.2, Definition 2.4 and Example 2.6 with the ensuing signature rule.
The calculation of both string images below is independent of path cones.
-/
namespace Strings.Crystal
open Letter

/-- Counts of 2,3,4 in row 1, of 3,4 in row 2 and of 4 in row 3.
    The remaining boxes are forced by marginal largeness. -/
structure Tab where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq, Repr

def highest : Tab := ⟨0,0,0,0,0,0⟩

/-- Columns ordered from right to left, each listed from top to bottom.
    Each height has one compulsory column [1,...,height]. -/
def columns (t : Tab) : List (List Nat) :=
  List.replicate t.c [4] ++ List.replicate t.b [3] ++ List.replicate t.a [2] ++
  [[1]] ++ List.replicate t.e [1,4] ++ List.replicate t.d [1,3] ++
  [[1,2]] ++ List.replicate t.f [1,2,4] ++ [[1,2,3]]

/-- Signature after cancellation. Surviving minus signs are counted by
    row, followed by p surviving plus signs. The candidate (i+1)-boxes
    in off-diagonal positions occur in increasing row order. -/
structure Sig where
  x : Nat
  y : Nat
  z : Nat
  p : Nat
  deriving DecidableEq, Repr

def idx : Letter → Nat
  | s1 => 1
  | s2 => 2
  | s3 => 3

def openN (s : Sig) (n : Nat) : Sig := { s with p := s.p + n }

/-- Each minus sign first consumes a pending plus. -/
def closeN (r : Nat) (s : Sig) (n : Nat) : Sig :=
  let rem := n - s.p
  let p := s.p - n
  match r with
  | 1 => ⟨s.x + rem, s.y, s.z, p⟩
  | 2 => ⟨s.x, s.y + rem, s.z, p⟩
  | _ => ⟨s.x, s.y, s.z + rem, p⟩

def readBox (i : Letter) (r v : Nat) (s : Sig) : Sig :=
  if v = idx i then openN s 1 else
  if v = idx i + 1 then closeN r s 1 else s

def readFrom (i : Letter) : Nat → Sig → List Nat → Sig
  | _, s, [] => s
  | r, s, v :: l => readFrom i (r+1) (readBox i r v s) l

def signature (i : Letter) (t : Tab) : Sig :=
  (columns t).foldl (readFrom i 1) ⟨0,0,0,0⟩

/-- Compute the effect of each whole block of identical columns. -/
private def times (f : Sig → Sig) (s : Sig) : Nat → Sig
  | 0 => s
  | n+1 => f (times f s n)

private theorem scan (i : Letter) (s : Sig) (n : Nat) (col : List Nat) :
    (List.replicate n col).foldl (readFrom i 1) s =
      times (fun x => readFrom i 1 x col) s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl

private theorem times_id (s : Sig) (n : Nat) :
    times (fun x => x) s n = s := by
  induction n <;> simp_all [times]

private theorem times_open (s : Sig) (n : Nat) :
    times (fun x => openN x 1) s n = openN s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih]; rfl

private theorem times_close (r : Nat) (s : Sig) (n : Nat) :
    times (fun x => closeN r x 1) s n = closeN r s n := by
  induction n with
  | zero => simp [times,closeN]; split <;> simp
  | succ n ih =>
    rw [times,ih]
    unfold closeN
    split <;> simp <;> omega

private theorem cancel (s : Sig) (r : Nat) : closeN r (openN s 1) 1 = s := by
  unfold closeN
  split <;> simp [openN]

theorem signature₁ (t : Tab) :
    signature s1 t = ⟨t.a,0,0,1+t.e+t.d⟩ := by
  simp only [signature, columns, List.foldl_append, List.foldl_cons, List.foldl_nil,
    scan, readFrom, readBox, idx, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
    cancel, times_open, times_close, times_id]
  simp [openN,closeN]

theorem signature₂ (t : Tab) :
    signature s2 t = ⟨t.b,t.d-t.a,0,t.a-t.d+1+t.f⟩ := by
  simp only [signature, columns, List.foldl_append, List.foldl_cons, List.foldl_nil,
    scan, readFrom, readBox, idx, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
    cancel, times_open, times_close, times_id]
  simp [openN,closeN]

theorem signature₃ (t : Tab) :
    signature s3 t = ⟨t.c,t.e-t.b,t.f-(t.b-t.e+t.d),t.b-t.e+t.d-t.f+1⟩ := by
  simp only [signature, columns, List.foldl_append, List.foldl_cons, List.foldl_nil,
    scan, readFrom, readBox, idx, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
    times_open, times_close, times_id]
  simp [openN,closeN]

/-- Act on the rightmost surviving minus. In row i, changing i+1 to i
    requires removal of the resulting standard height-i column. This
    just decrements the corresponding free count. In higher rows one
    free count decreases and its left neighbour increases. -/
def raise (i : Letter) (t : Tab) : Option Tab :=
  let s := signature i t
  match i with
  | s1 =>
    if s.x > 0 then some {t with a := t.a-1} else none
  | s2 =>
    if s.y > 0 then some {t with d := t.d-1} else
    if s.x > 0 then some {t with b := t.b-1, a := t.a+1} else none
  | s3 =>
    if s.z > 0 then some {t with f := t.f-1} else
    if s.y > 0 then some {t with e := t.e-1, d := t.d+1} else
    if s.x > 0 then some {t with c := t.c-1, b := t.b+1} else none

def powers (i : Letter) : Nat → Tab → Option Tab
  | 0, t => some t
  | n+1, t => (raise i t).bind (powers i n)

/-- The actual string coordinate is the largest successful power. -/
def MaxRaise (i : Letter) (t : Tab) (n : Nat) (u : Tab) : Prop :=
  powers i n t = some u ∧ ∀ m, n < m → powers i m t = none

/-- String coordinates in word order, defined only via iterated raising. -/
inductive Trace : Word → Tab → List Int → Tab → Prop where
  | nil {t} : Trace [] t [] t
  | cons {i w t n u p v} :
      MaxRaise i t n u → Trace w u p v → Trace (i :: w) t ((n : Int) :: p) v

def coords (x : Pt) : List Int := [x.a,x.b,x.c,x.d,x.e,x.f]

def Image (w : Word) (x : Pt) : Prop := ∃ t u, Trace w t (coords x) u

/-- Closed formulas to be proved from the signature, not used by Image. -/
def eps : Letter → Tab → Nat
  | s1, t => t.a
  | s2, t => t.b + (t.d - t.a)
  | s3, t => t.c + (t.e - t.b) + (t.f - (t.b - t.e + t.d))

def cleared : Letter → Tab → Tab
  | s1, t => {t with a := 0}
  | s2, t => {t with a := t.a+t.b, b := 0, d := min t.d t.a}
  | s3, t => {t with b := t.b+t.c, c := 0, d := t.d+(t.e-t.b),
                     e := min t.e t.b, f := min t.f (t.b-t.e+t.d)}

theorem no_more (i : Letter) (t : Tab) (h : raise i t = none) :
    eps i t = 0 ∧ cleared i t = t := by
  cases t
  cases i <;> simp only [raise, signature₁, signature₂, signature₃] at h <;>
    split at h <;> try contradiction
  all_goals repeat' first | split at h | contradiction
  all_goals simp [eps,cleared] <;> omega

theorem one_less (i : Letter) (t u : Tab) (h : raise i t = some u) :
    eps i t = eps i u + 1 ∧ cleared i t = cleared i u := by
  cases i <;> simp only [raise, signature₁, signature₂, signature₃] at h
  all_goals repeat' first | split at h | contradiction
  all_goals
    have e := Option.some.inj h
    subst u
    simp [eps,cleared] <;> omega

theorem maximum (i : Letter) (t : Tab) : MaxRaise i t (eps i t) (cleared i t) := by
  generalize ht : eps i t = k
  induction k generalizing t with
  | zero =>
    cases h : raise i t with
    | none =>
      rw [(no_more i t h).2]
      refine ⟨rfl, ?_⟩
      rintro (_|m) hm
      · omega
      · simp [powers,h]
    | some u => have := (one_less i t u h).1; omega
  | succ k ih =>
    cases h : raise i t with
    | none => have := (no_more i t h).1; omega
    | some u =>
      obtain ⟨he,hc⟩ := one_less i t u h
      obtain ⟨done, fail⟩ := ih u (by omega)
      rw [hc]
      refine ⟨by simpa [powers,h] using done, ?_⟩
      rintro (_|m) hm
      · omega
      · simpa [powers,h] using fail m (by omega)

theorem max_unique {i : Letter} {t u : Tab} {n : Nat} (h : MaxRaise i t n u) :
    n = eps i t ∧ u = cleared i t := by
  obtain ⟨hm,hf⟩ := maximum i t
  obtain ⟨hs,hg⟩ := h
  have eq : n = eps i t := by
    rcases Nat.lt_trichotomy n (eps i t) with lt|eq|gt
    · rw [hg _ lt] at hm; contradiction
    · exact eq
    · rw [hf _ gt] at hs; contradiction
  exact ⟨eq,Option.some.inj (hs.symm.trans (eq.symm ▸ hm))⟩

def run : Word → Tab → List Int × Tab
  | [], t => ([], t)
  | i :: w, t =>
    let r := run w (cleared i t)
    ((eps i t : Int) :: r.1, r.2)

theorem run_trace (w : Word) (t : Tab) : Trace w t (run w t).1 (run w t).2 := by
  induction w generalizing t with
  | nil => exact .nil
  | cons i w ih => exact .cons (maximum i t) (ih (cleared i t))

theorem trace_spec {w : Word} {t : Tab} {p : List Int} {u : Tab} :
    Trace w t p u ↔ run w t = (p,u) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨rfl,rfl⟩ := max_unique h
      simp only [run,ih]
  · intro h
    have H := run_trace w t
    rw [h] at H
    exact H

/-- Closed forms for the two string maps. -/
def param₁ (t : Tab) : Pt :=
  ⟨t.a,t.b+t.d,t.b,t.c+t.e+t.f,t.c+t.e,t.c⟩

def param₂ (t : Tab) : Pt :=
  ⟨t.a,t.b+t.d,t.c+t.e+t.f,(t.c : Int)+↑(t.e-t.b),t.b+t.c,min t.b t.e⟩

theorem run₁ (t : Tab) : run w₁ t = (coords (param₁ t),highest) := by
  simp [w₁,run,eps,cleared,param₁,coords,highest] <;> omega

theorem run₂ (t : Tab) : run w₂ t = (coords (param₂ t),highest) := by
  simp [w₂,run,eps,cleared,param₂,coords,highest] <;> omega

theorem lands₁ (t : Tab) : C₁ (param₁ t) := by
  simp only [C₁,param₁]
  omega

theorem lands₂ (t : Tab) : C₂ (param₂ t) := by
  simp only [C₂,param₂]
  omega

def inverse₁ (x : Pt) : Tab :=
  ⟨x.a.toNat,x.c.toNat,x.f.toNat,(x.b-x.c).toNat,(x.e-x.f).toNat,(x.d-x.e).toNat⟩

def inverse₂ (x : Pt) : Tab :=
  let c := min (x.e - x.f) x.d
  ⟨x.a.toNat,(x.e-c).toNat,c.toNat,(x.b-x.e+c).toNat,
    (x.d+x.f-c).toNat,(x.c-x.d-x.f).toNat⟩

theorem left₁ (t : Tab) : inverse₁ (param₁ t) = t := by
  cases t
  simp only [inverse₁,param₁,Tab.mk.injEq]
  omega

theorem left₂ (t : Tab) : inverse₂ (param₂ t) = t := by
  cases t
  simp only [inverse₂,param₂,Tab.mk.injEq]
  omega

theorem right₁ (x : Pt) (h : C₁ x) : param₁ (inverse₁ x) = x := by
  cases x
  simp only [C₁,inverse₁,param₁,Pt.mk.injEq] at *
  omega

theorem right₂ (x : Pt) (h : C₂ x) : param₂ (inverse₂ x) = x := by
  cases x
  simp only [C₂,inverse₂,param₂,Pt.mk.injEq] at *
  omega

theorem image_of_formula (w : Word) (f : Tab → Pt) (g : Pt → Tab) (C : Pt → Prop)
    (flow : ∀ t, run w t = (coords (f t),highest))
    (lands : ∀ t, C (f t)) (right : ∀ x, C x → f (g x) = x) :
    Image w = C := by
  funext x
  apply propext
  constructor
  · rintro ⟨t,u,h⟩
    rw [trace_spec,flow] at h
    have eq : f t = x := by
      have hc := (Prod.mk.inj h).1
      cases e : f t with
      | mk =>
        rw [e] at hc
        cases x
        simpa [coords] using hc
    exact eq ▸ lands t
  · intro h
    exact ⟨g x, highest, trace_spec.mpr (by rw [flow,right x h])⟩

theorem image₁ : Image w₁ = C₁ :=
  image_of_formula w₁ param₁ inverse₁ C₁ run₁ lands₁ right₁

theorem image₂ : Image w₂ = C₂ :=
  image_of_formula w₂ param₂ inverse₂ C₂ run₂ lands₂ right₂

/-- The path and raising-operator definitions agree on both witnesses.
    The direct disproof below does not need this lemma. -/
theorem agreement :
    Image w₁ = StringCone w₁ ∧ Image w₂ = StringCone w₂ :=
  ⟨image₁.trans cone₁.symm, image₂.trans cone₂.symm⟩

/-- Count the irreducibles in the actual string image of a word. -/
def HasAtomCount (w : Word) (n : Nat) : Prop :=
  ∃ S : List Pt, S.Nodup ∧ S.length = n ∧ ∀ x, Atom (Image w) x ↔ x ∈ S

theorem count_unique {w : Word} {m n : Nat}
    (h : HasAtomCount w m) (k : HasAtomCount w n) : m = n := by
  obtain ⟨s,hs,rfl,es⟩ := h
  obtain ⟨t,ht,rfl,et⟩ := k
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro a
  have e := (es a).symm.trans (et a)
  rw [hs.count, ht.count]
  by_cases ha : a ∈ s
  · simp [ha,e.mp ha]
  · simp [ha,mt e.mpr ha]

theorem six : HasAtomCount w₁ 6 := by
  unfold HasAtomCount
  rw [image₁]
  exact ⟨S₁, by decide, rfl, first⟩

theorem seven : HasAtomCount w₂ 7 := by
  unfold HasAtomCount
  rw [image₂]
  exact ⟨S₂, by decide, rfl, second⟩

theorem generators₁ : MinimalGenerators (Atom (Image w₁)) (Image w₁) := by
  rw [image₁]
  apply minimal_generators
  · simp [C₁,O]
  · intros
    simp only [C₁,plus] at *
    omega
  · rintro ⟨a,b,c,d,e,f⟩ h h0
    simp [C₁,O,weight] at *
    omega

theorem generators₂ : MinimalGenerators (Atom (Image w₂)) (Image w₂) := by
  rw [image₂]
  apply minimal_generators
  · simp [C₂,O]
  · intros
    simp only [C₂,plus] at *
    omega
  · rintro ⟨a,b,c,d,e,f⟩ h h0
    simp [C₂,O,weight] at *
    omega

theorem counterexample :
    ∃ u v : Word, ReducedLongest u ∧ ReducedLongest v ∧
      MinimalGenerators (Atom (Image u)) (Image u) ∧
      MinimalGenerators (Atom (Image v)) (Image v) ∧
      HasAtomCount u 6 ∧ HasAtomCount v 7 ∧
      ¬ ∃ n, HasAtomCount u n ∧ HasAtomCount v n := by
  refine ⟨w₁,w₂,reduced₁,reduced₂,generators₁,generators₂,six,seven,?_⟩
  rintro ⟨n,h,k⟩
  have : (6 : Nat) = 7 := (count_unique six h).trans (count_unique k seven)
  contradiction

def WordIndependentA3 : Prop :=
  ∃ n, ∀ w : Word, ReducedLongest w → HasAtomCount w n

theorem disproof : ¬ WordIndependentA3 := by
  obtain ⟨u,v,hu,hv,_,_,_,_,different⟩ := counterexample
  rintro ⟨n,h⟩
  exact different ⟨n,h u hu,h v hv⟩

#print axioms Strings.Crystal.agreement
#print axioms Strings.Crystal.counterexample
#print axioms Strings.Crystal.disproof
end Strings.Crystal
