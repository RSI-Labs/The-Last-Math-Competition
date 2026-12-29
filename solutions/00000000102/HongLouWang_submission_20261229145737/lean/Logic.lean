module

public import Base
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Computability.Halting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace TLMC.P00000000102

/-- De Bruijn terms with `k` variables. -/
inductive Tm (k : ℕ)
  | var (i : Fin k)
  | add (x y : Tm k)

/-- Formulas of the language with addition, equality, and primality. -/
inductive Fm : ℕ → Type
  | eq {k} (x y : Tm k) : Fm k
  | prime {k} (x : Tm k) : Fm k
  | conj {k} (p q : Fm k) : Fm k
  | neg {k} (p : Fm k) : Fm k
  | ex {k} (p : Fm (k+1)) : Fm k

abbrev Val (k : ℕ) := Fin k → ℕ

variable {k : ℕ}

def Tm.eval (v : Val k) : Tm k → ℕ
  | var i => v i
  | add x y => x.eval v + y.eval v

def Fm.eval : {k : ℕ} → Fm k → Val k → Prop
  | _, eq x y, v => x.eval v = y.eval v
  | _, prime x, v => Nat.Prime (x.eval v)
  | _, conj p q, v => p.eval v ∧ q.eval v
  | _, neg p, v => ¬ p.eval v
  | _, ex p, v => ∃ x, p.eval (Fin.cons x v)

def Tm.num : Tm k → ℕ
  | var i => Nat.pair 0 i.val
  | add x y => Nat.pair 1 (Nat.pair x.num y.num)

def Fm.num : {k : ℕ} → Fm k → ℕ
  | _, eq x y => Nat.pair 0 (Nat.pair x.num y.num)
  | _, prime x => Nat.pair 1 x.num
  | _, conj p q => Nat.pair 2 (Nat.pair p.num q.num)
  | _, neg p => Nat.pair 3 p.num
  | _, ex p => Nat.pair 4 p.num

theorem Tm.num_inj {p q : Tm k} (h : p.num = q.num) : p = q := by
  induction p generalizing q <;> cases q <;> simp [num, Nat.pair_eq_pair] at * <;> grind

theorem Fm.num_inj {p q : Fm k} (h : p.num = q.num) : p = q := by
  induction p <;> cases q <;> simp [num, Nat.pair_eq_pair] at * <;>
    grind [Tm.num_inj]

/-- Set of Gödel numbers of the true sentences. -/
def Theory (n : ℕ) := ∃ p : Fm 0, p.num = n ∧ p.eval Fin.elim0

theorem theory_num (p : Fm 0) : Theory p.num ↔ p.eval Fin.elim0 :=
  ⟨fun ⟨_,e,h⟩ ↦ Fm.num_inj e ▸ h, fun h ↦ ⟨p,rfl,h⟩⟩

namespace Interpretation

/-- Semantic closure lemmas for constructing formulas without variable capture. -/
def D (P : Val k → Prop) := ∃ p : Fm k, ∀ v, p.eval v ↔ P v

def V (x : Val k → ℕ) := ∃ i, ∀ v, x v = v i

theorem vr (i : Fin k) : V fun v : Val k ↦ v i := ⟨i, fun _ ↦ rfl⟩

variable {x y : Val k → ℕ} {P Q : Val k → Prop}

theorem V.lift (h : V x) : V fun v : Val (k+1) ↦ x (Fin.tail v) :=
  let ⟨i,e⟩ := h; ⟨i.succ, fun v ↦ e (Fin.tail v)⟩

theorem D.and (h : D P) (g : D Q) : D fun v ↦ P v ∧ Q v :=
  let ⟨p,hp⟩ := h; let ⟨q,hq⟩ := g
  ⟨.conj p q, fun v ↦ and_congr (hp v) (hq v)⟩

theorem D.not (h : D P) : D fun v ↦ ¬ P v :=
  let ⟨p,hp⟩ := h; ⟨.neg p, fun v ↦ not_congr (hp v)⟩

theorem D.iff (h : D P) (e : ∀ v, P v ↔ Q v) : D Q :=
  let ⟨p,hp⟩ := h; ⟨p, fun v ↦ (hp v).trans (e v)⟩

theorem D.imp (h : D P) (g : D Q) : D fun v ↦ P v → Q v :=
  (h.and g.not).not.iff fun _ ↦ by tauto

theorem D.or (h : D P) (g : D Q) : D fun v ↦ P v ∨ Q v :=
  (h.not.imp g).iff fun _ ↦ by tauto

theorem de {A : Val k → ℕ → Prop}
    (h : D fun v : Val (k+1) ↦ A (Fin.tail v) (v 0)) : D fun v ↦ ∃ a, A v a :=
  let ⟨p,hp⟩ := h
  ⟨.ex p, fun v ↦ exists_congr fun a ↦ by simpa using hp (Fin.cons a v)⟩

theorem da {A : Val k → ℕ → Prop}
    (h : D fun v : Val (k+1) ↦ A (Fin.tail v) (v 0)) : D fun v ↦ ∀ a, A v a :=
  (de (A := fun v a ↦ ¬ A v a) h.not).not.iff fun _ ↦ by simp

theorem df {n} {A : Val k → Fin n → Prop} (h : ∀ i, D fun v ↦ A v i) :
    D fun v ↦ ∀ i, A v i := by
  induction n with
  | zero =>
    have t : D fun v : Val k ↦ ∃ a : ℕ, a = a :=
      ⟨.ex (.eq (.var 0) (.var 0)), fun _ ↦ Iff.rfl⟩
    exact t.iff fun _ ↦ by simp
  | succ n ih =>
    exact ((h 0).and (ih (A := fun v i ↦ A v i.succ) fun i ↦ h i.succ)).iff
      fun _ ↦ Fin.forall_fin_succ.symm

theorem dv {n : ℕ} {A : Val k → Val n → Prop}
    (h : ∀ {l} (r : Val l → Val k) (z : Val l → Val n),
      (∀ i, V fun v ↦ r v i) → (∀ i, V fun v ↦ z v i) → D fun v ↦ A (r v) (z v)) :
    D fun v ↦ ∃ z, A v z := by
  induction n generalizing k with
  | zero => exact (h id (fun _ ↦ Fin.elim0) vr (fun i ↦ i.elim0)).iff fun v ↦
      ⟨fun t ↦ ⟨_,t⟩, fun ⟨z,t⟩ ↦ (Subsingleton.elim z (Fin.elim0 : Val 0)) ▸ t⟩
  | succ n ih =>
    have aux : D fun v : Val (k+1) ↦ ∃ z : Val n, A (Fin.tail v) (Fin.cons (v 0) z) := by
      apply ih (A := fun v z ↦ A (Fin.tail v) (Fin.cons (v 0) z))
      intro l r z hr hz
      apply h (fun v ↦ Fin.tail (r v)) (fun v ↦ Fin.cons (r v 0) (z v)) (fun i ↦ hr i.succ)
      exact Fin.cases (by simpa using hr 0) (fun i ↦ by simpa using hz i)
    exact (de (A := fun v x ↦ ∃ z : Val n, A v (Fin.cons x z)) aux).iff fun v ↦
      ⟨fun ⟨x,z,t⟩ ↦ ⟨_,t⟩, fun ⟨z,t⟩ ↦ ⟨z 0,Fin.tail z,by simpa⟩⟩

/-- Semantic term witnesses. -/
def T (x : Val k → ℕ) := ∃ t : Tm k, ∀ v, t.eval v = x v

theorem V.term (h : V x) : T x := let ⟨i,hi⟩ := h; ⟨.var i, fun v ↦ (hi v).symm⟩

theorem T.add (h : T x) (g : T y) : T fun v ↦ x v + y v :=
  let ⟨a,ha⟩ := h; let ⟨b,hb⟩ := g
  ⟨.add a b, fun v ↦ congrArg₂ (· + ·) (ha v) (hb v)⟩

theorem T.eq (h : T x) (g : T y) : D fun v ↦ x v = y v :=
  let ⟨a,ha⟩ := h; let ⟨b,hb⟩ := g
  ⟨.eq a b, fun v ↦ by simp only [Fm.eval, ha, hb]⟩

theorem T.pr (h : T x) : D fun v ↦ Nat.Prime (x v) :=
  let ⟨a,ha⟩ := h; ⟨.prime a, fun v ↦ by simp only [Fm.eval, ha]⟩

def TmUp (t : Tm k) : Tm (k+1) := match t with
  | .var i => .var i.succ
  | .add a b => .add (TmUp a) (TmUp b)

theorem T.lift (h : T x) : T fun v : Val (k+1) ↦ x (Fin.tail v) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨TmUp t, fun v ↦ ?_⟩
  simp only [← ht]
  clear ht
  induction t <;> simp [TmUp, Tm.eval, Fin.tail, *]

theorem T.le (h : T x) (g : T y) : D fun v ↦ x v ≤ y v :=
  (de (A := fun v z ↦ x v + z = y v) ((h.lift.add (vr 0).term).eq g.lift)).iff
    fun _ ↦ ⟨fun ⟨_,e⟩ ↦ e ▸ Nat.le_add_right _ _, fun h ↦ ⟨_, Nat.add_sub_of_le h⟩⟩

theorem T.lt (h : T x) (g : T y) : D fun v ↦ x v < y v :=
  (g.le h).not.iff fun _ ↦ not_le

theorem dmark {a b h t : Val k → ℕ} (ha : V a) (hb : V b) (hh : V h) (ht : V t) (hx : T x) :
    D fun v ↦ Mark (a v) (b v) (h v) (t v) (x v) := by
  unfold Mark
  apply D.and (hx.le ht.term)
  apply de
  have w := (vr (0 : Fin (k+1))).term
  exact (w.le hh.lift.term).and (((ha.lift.term.add w).pr).and
    ((hb.lift.term.add (w.add hx.lift)).pr.and ((w.add hx.lift).le hh.lift.term)))

/- The initial marked interval consists of d, 4d, 16d, ... .  A translated mark
at x + 2y records an ordered pair of elements of this domain. -/
abbrev Ctx := Val 6

def M (c : Ctx) := Mark (c 2) (c 3) (c 4) (c 5)
def Dom (c : Ctx) (x : ℕ) := x ≤ c 1 ∧ M c x
def quad (x : ℕ) := (x+x)+(x+x)
def Edge (c : Ctx) (r x y : ℕ) := M c (r + (x + (y+y)))
def Good (c : Ctx) := c 0 < c 0 + c 0 ∧
  ∀ x, Dom c x → x = c 0 ∨ ∃ z, Dom c z ∧ z < x ∧ x = quad z

def rep (c : Ctx) (i : ℕ) := c 0 * 4^i

@[simp] theorem rep_zero (c : Ctx) : rep c 0 = c 0 := by simp [rep]

theorem rep_succ (c : Ctx) (i) : rep c (i+1) = quad (rep c i) := by
  simp only [rep, pow_succ, ← Nat.mul_assoc, quad]; omega

theorem Good.pos {c : Ctx} (h : Good c) : 0 < c 0 := by have := h.1; omega

theorem repInj {c : Ctx} (h : 0 < c 0) : Function.Injective (rep c) := by
  intro i j e
  have e' := Nat.eq_of_mul_eq_mul_left h e
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp e'.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp e'.ge)

theorem Good.read {c : Ctx} (h : Good c) (x : ℕ) (hx : Dom c x) : ∃ i, x = rep c i := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases h.2 x hx with e | ⟨z,hz,lt,e⟩
    · exact ⟨0, by simpa⟩
    obtain ⟨i,rfl⟩ := ih z lt hz
    exact ⟨i+1, e.trans (rep_succ c i).symm⟩

abbrev Vars {n} (z : Val k → Val n) := ∀ i, V fun v ↦ z v i

theorem Vars.lift {n} {z : Val k → Val n} (h : Vars z) :
    Vars fun v : Val (k+1) ↦ z (Fin.tail v) := fun i ↦ (h i).lift

theorem Vars.reindex {l n} {z : Val k → Val n} {r : Val l → Val k} (h : Vars z)
    (g : Vars r) : Vars fun v ↦ z (r v) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := g a
  exact ⟨b, fun v ↦ (ha (r v)).trans (hb v)⟩

variable {c : Val k → Ctx}

theorem ddom (hc : Vars c) (hx : V x) : D fun v ↦ Dom (c v) (x v) :=
  (hx.term.le (hc 1).term).and (dmark (hc 2) (hc 3) (hc 4) (hc 5) hx.term)

theorem dedge {r} (hc : Vars c) (hr : V r) (hx : V x) (hy : V y) :
    D fun v ↦ Edge (c v) (r v) (x v) (y v) :=
  dmark (hc 2) (hc 3) (hc 4) (hc 5) (hr.term.add (hx.term.add (hy.term.add hy.term)))

theorem dquad (hx : V x) : T fun v ↦ quad (x v) :=
  (hx.term.add hx.term).add (hx.term.add hx.term)

theorem dgood (hc : Vars c) : D fun v ↦ Good (c v) := by
  unfold Good
  have a := (hc 0).term
  apply D.and (a.lt (a.add a))
  apply da
  apply D.imp (ddom hc.lift (vr 0))
  apply D.or ((vr 0).term.eq a.lift)
  apply de
  have z := vr (0 : Fin (k+2))
  have x' := (vr (0 : Fin (k+1))).lift.term
  exact (ddom hc.lift.lift z).and ((z.term.lt x').and (x'.eq (dquad z)))

/-- Every binary relation on the finite domain is available via a translation parameter. -/
structure Rich (c : Ctx) (m : ℕ) : Prop where
  good : Good c
  dom : ∀ i ≤ m, Dom c (rep c i)
  table : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, p.1 ≤ m ∧ p.2 ≤ m) →
    ∃ r, ∀ x y, Dom c x → Dom c y → (Edge c r x y ↔
      ∃ p ∈ s, x = rep c p.1 ∧ y = rep c p.2)

theorem Rich.mono {c : Ctx} {m n} (h : Rich c n) (e : m ≤ n) : Rich c m :=
  ⟨h.good, fun i hi ↦ h.dom i (hi.trans e), fun s hs ↦ h.table s fun p hp ↦
    ⟨(hs p hp).1.trans e, (hs p hp).2.trans e⟩⟩

def addr (p : ℕ × ℕ) : ℕ := 4^p.1 + (4^p.2 + 4^p.2)

theorem addrInj : Function.Injective addr := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  simp only [addr] at e
  induction i generalizing j k l <;> cases j <;> cases k <;> cases l <;>
    simp only [pow_succ, pow_zero] at e <;> try omega
  case zero.zero.zero.zero => rfl
  case zero.succ.zero.succ j l =>
    have : j = l := le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (by omega))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (by omega))
    rw [this]
  case succ.zero.succ.zero i _ k =>
    have : i = k := le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (by omega))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (by omega))
    rw [this]
  case succ.succ.succ.succ i ih j k l =>
    have := ih (j := j) (k := k) (l := l) (by omega)
    cases this; rfl

open Finset Encodable

def shift (B : ℕ) (s : Finset (ℕ × ℕ)) := B * (encode s + 1)

theorem shift_inj {B a b : ℕ} {s t : Finset (ℕ × ℕ)} (ha : a < B) (hb : b < B)
    (e : shift B s + a = shift B t + b) : s = t ∧ a = b := by
  unfold shift at e
  have u := congrArg (· % B) e
  rw [Nat.add_comm _ a, Nat.add_comm _ b, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at u
  have w : encode s + 1 = encode t + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (by omega)
  exact ⟨encode_injective (by omega), u⟩

abbrev Coding := ∀ s : Finset ℕ, ∃ d a b h t : ℕ, 0 < d ∧
  ∀ x : ℕ, Mark a b h t x ↔ ∃ i ∈ s, x = d * i

theorem richExists (code : Coding) (m : ℕ) : ∃ c, Rich c m := by
  let U := range (m+1)
  let B := 4^m * 4
  let A := U.image (fun i ↦ 4^i)
  let F := (U ×ˢ U).powerset
  let G := F.biUnion fun s ↦ s.image fun p ↦ shift B s + addr p
  have small : ∀ p ∈ U ×ˢ U, addr p < B := by
    intro p hp
    obtain ⟨i,j⟩ := mem_product.mp hp
    have hi := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt_succ (mem_range.mp i))
    have hj := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt_succ (mem_range.mp j))
    have := Nat.pow_pos (by decide : 0 < 4) (n := m)
    unfold addr B; omega
  have large : ∀ x ∈ G, 4^m < x := by
    intro x hx
    obtain ⟨s,hs,e⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp e
    have := Nat.pow_pos (by decide : 0 < 4) (n := m)
    unfold shift B; rw [Nat.mul_succ]; omega
  obtain ⟨d,a,b,h,t,hd,E⟩ := code (A ∪ G)
  let c : Ctx := ![d,d * 4^m,a,b,h,t]
  have c0 : c 0 = d := rfl
  have c1 : c 1 = d * 4^m := rfl
  have cm : ∀ x, M c x ↔ ∃ i ∈ A ∪ G, x = d*i := E
  have dm : ∀ i ≤ m, Dom c (rep c i) := by
    intro i hi
    exact ⟨Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hi),
      (cm _).mpr ⟨4^i, mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩),rfl⟩⟩
  have dec : ∀ x, Dom c x → ∃ i ∈ U, x = rep c i := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨y,hy,rfl⟩ := (cm x).mp hx'
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨i,hi,rfl⟩
    · exact False.elim ((large y hy).not_ge (Nat.le_of_mul_le_mul_left hx hd))
  refine ⟨c,⟨⟨by rw [c0]; omega, ?_⟩,dm,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := dec x hx
    cases i with
    | zero => exact .inl (rep_zero c)
    | succ i =>
      have := mem_range.mp hi
      refine .inr ⟨_,dm i (by omega),?_,rep_succ c i⟩
      exact (Nat.mul_lt_mul_left hd).mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro s hs
    have sf : s ∈ F := mem_powerset.mpr fun p hp ↦ mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hs p hp).1),mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2)⟩
    refine ⟨d * shift B s, ?_⟩
    intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := dec x hx
    obtain ⟨j,hj,rfl⟩ := dec y hy
    have hp : (i,j) ∈ U ×ˢ U := mem_product.mpr ⟨hi,hj⟩
    have e : Edge c (d * shift B s) (rep c i) (rep c j) ↔ shift B s + addr (i,j) ∈ A ∪ G := by
      unfold Edge rep
      rw [cm,c0,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
      exact ⟨fun ⟨z,hz,w⟩ ↦ Nat.eq_of_mul_eq_mul_left hd w ▸ hz, fun hz ↦ ⟨_,hz,rfl⟩⟩
    rw [e]
    constructor
    · intro hw
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨r,hr,er⟩ := mem_image.mp hw
        have := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt_succ (mem_range.mp hr))
        have := Nat.pow_pos (by decide : 0 < 4) (n := m)
        unfold shift B at er; rw [Nat.mul_succ] at er; omega
      · obtain ⟨s',hs',w⟩ := mem_biUnion.mp hw
        obtain ⟨p,hp',ep⟩ := mem_image.mp w
        obtain ⟨rfl,ee⟩ := shift_inj (small _ (mem_powerset.mp hs' hp')) (small _ hp) ep
        obtain rfl := addrInj ee
        exact ⟨_,hp',rfl,rfl⟩
    · rintro ⟨p,hp',e1,e2⟩
      have inj : Function.Injective (rep c) := repInj hd
      have ep : (i,j) = p := Prod.ext (inj e1) (inj e2)
      exact mem_union_right _ (mem_biUnion.mpr ⟨s,sf,mem_image.mpr ⟨p,hp',by rw [ep]⟩⟩)

variable {n m : ℕ}

/-- Sufficiently rich contexts; finite intersections preserve this condition. -/
def Eventually (A : Ctx → Prop) := ∃ m, ∀ c, Rich c m → A c

theorem Eventually.and {P Q : Ctx → Prop} (p : Eventually P) (q : Eventually Q) :
    Eventually fun c ↦ P c ∧ Q c :=
  let ⟨i,h⟩ := p; let ⟨j,g⟩ := q
  ⟨max i j,fun c hc ↦ ⟨h c (hc.mono (le_max_left _ _)),g c (hc.mono (le_max_right _ _))⟩⟩

theorem Eventually.imp {P Q : Ctx → Prop} (p : Eventually P) (e : ∀ c, P c → Q c) :
    Eventually Q := let ⟨i,h⟩ := p; ⟨i,fun c hc ↦ e c (h c hc)⟩

theorem ev_all {α : Type} [Fintype α] {P : Ctx → α → Prop}
    (p : ∀ i, Eventually fun c ↦ P c i) : Eventually fun c ↦ ∀ i, P c i := by
  unfold Eventually at p
  choose b hb using p
  exact ⟨univ.sup b,fun c hc i ↦ hb i c (hc.mono (le_sup (mem_univ i)))⟩

theorem ev_dom (i) : Eventually fun c ↦ Dom c (rep c i) := ⟨i,fun _ hc ↦ hc.dom i le_rfl⟩

theorem ev_table (s : Finset (ℕ × ℕ)) : Eventually fun c ↦
    ∃ r, ∀ x y, Dom c x → Dom c y → (Edge c r x y ↔
      ∃ p ∈ s, x = rep c p.1 ∧ y = rep c p.2) := by
  refine ⟨s.sup (fun p ↦ max p.1 p.2),fun c hc ↦ hc.table s ?_⟩
  exact fun _ hp ↦ max_le_iff.mp (le_sup (f := fun p ↦ max p.1 p.2) hp)

abbrev Graph (n) := Ctx → Val n → ℕ → Prop

def Express (R : Graph n) := ∀ {k} {c : Val k → Ctx} {a : Val k → Val n} {z},
  Vars c → Vars a → V z → D fun v ↦ R (c v) (a v) (z v)

def scale (c : Ctx) (a : Val n) : Val n := fun i ↦ rep c (a i)

/-- Soundness is unconditional on good contexts, even if some tables are missing.
Completeness requires only a finite bound depending on the inputs. -/
structure Realizes (f : Val n → ℕ) (R : Graph n) : Prop where
  expr : Express R
  sound : ∀ c, Good c → ∀ a z, R c (scale c a) z → z = rep c (f a)
  complete : ∀ a, Eventually fun c ↦ R c (scale c a) (rep c (f a))

def HasGraph (f : Val n → ℕ) := ∃ R, Realizes f R

theorem graph_comp {f : Val n → ℕ} {g : Fin n → Val m → ℕ}
    (hf : HasGraph f) (hg : ∀ i, HasGraph (g i)) :
    HasGraph fun a ↦ f (fun i ↦ g i a) := by
  obtain ⟨R,hR⟩ := hf
  unfold HasGraph at hg
  choose S hS using hg
  refine ⟨fun c a z ↦ ∃ w : Val n, (∀ i, S i c a (w i)) ∧ R c w z,?_,?_,?_⟩
  · intro k c a z hc ha hz
    apply dv
    intro l r w hr hw
    exact (df fun i ↦ (hS i).expr (hc.reindex hr) (ha.reindex hr) (hw i)).and
      (hR.expr (hc.reindex hr) hw (show V (fun v ↦ z (r v)) from by
        obtain ⟨j,hj⟩ := hz
        obtain ⟨i,hi⟩ := hr j
        exact ⟨i, fun v ↦ (hj (r v)).trans (hi v)⟩))
  · rintro c hc a z ⟨w,hw,hz⟩
    have e : w = scale c (fun i ↦ g i a) := funext fun i ↦ (hS i).sound c hc a _ (hw i)
    subst w
    exact hR.sound c hc _ z hz
  · intro a
    exact ((ev_all (P := fun c i ↦ S i c (scale c a) (rep c (g i a)))
      (fun i ↦ (hS i).complete a)).and (hR.complete (fun i ↦ g i a))).imp
        fun c h ↦ ⟨scale c (fun i ↦ g i a), h⟩

def push (x : ℕ) (a : Val n) : Val (n+1) := Fin.cons x a

theorem Vars.push {a : Val k → Val n} (ha : Vars a) (hx : V x) :
    Vars fun v ↦ Interpretation.push (x v) (a v) :=
  Fin.cases (by simpa [Interpretation.push] using hx)
    (fun i ↦ by simpa [Interpretation.push] using ha i)

theorem Vars.tail {a : Val k → Val (n+1)} (ha : Vars a) :
    Vars fun v ↦ Fin.tail (a v) := fun i ↦ ha i.succ

theorem scale_push (c : Ctx) (x) (a : Val n) :
    scale c (push x a) = push (rep c x) (scale c a) := by
  funext i
  cases i using Fin.cases <;> simp [scale,push]

theorem scale_tail (c : Ctx) (a : Val (n+1)) :
    Fin.tail (scale c a) = scale c (Fin.tail a) := rfl

def runRec (f : Val n → ℕ) (g : Val (n+2) → ℕ) (a : Val n) (i : ℕ) : ℕ :=
  Nat.rec (f a) (fun j b ↦ g (push j (push b a))) i

/-- A local predecessor condition for every entry, not a requirement that the
translation chosen by the formula encode a total function. -/
def Trace (R : Graph n) (S : Graph (n+2)) : Graph (n+1) := fun c a z ↦
  ∃ r, Dom c (a 0) ∧ Dom c z ∧ Edge c r (a 0) z ∧
    ∀ x y, Dom c x → Dom c y → Edge c r x y →
      (x = c 0 ∧ R c (Fin.tail a) y) ∨
      ∃ i j, Dom c i ∧ Dom c j ∧ Edge c r i j ∧ x = quad i ∧
        S c (push i (push j (Fin.tail a))) y

theorem traceExpr {R : Graph n} {S : Graph (n+2)} (hR : Express R) (hS : Express S) :
    Express (Trace R S) := by
  intro k c a z hc ha hz
  unfold Trace
  apply de
  apply D.and (ddom hc.lift (ha 0).lift)
  apply D.and (ddom hc.lift hz.lift)
  apply D.and (dedge hc.lift (vr 0) (ha 0).lift hz.lift)
  apply da
  apply da
  have hc' := hc.lift.lift.lift
  have ha' := ha.tail.lift.lift.lift
  have hr := (vr (0 : Fin (k+1))).lift.lift
  have hx := (vr (0 : Fin (k+2))).lift
  have hy := vr (0 : Fin (k+3))
  apply D.imp (ddom hc' hx)
  apply D.imp (ddom hc' hy)
  apply D.imp (dedge hc' hr hx hy)
  apply D.or ((hx.term.eq (hc' 0).term).and (hR hc' ha' hy))
  apply de
  apply de
  have hi := (vr (0 : Fin (k+4))).lift
  have hj := vr (0 : Fin (k+5))
  apply D.and (ddom hc'.lift.lift hi)
  apply D.and (ddom hc'.lift.lift hj)
  apply D.and (dedge hc'.lift.lift hr.lift.lift hi hj)
  apply D.and (hx.lift.lift.term.eq (dquad hi))
  exact hS hc'.lift.lift ((ha'.lift.lift.push hj).push hi) hy.lift.lift

theorem traceSound {R : Graph n} {S : Graph (n+2)} {f g}
    (hR : Realizes f R) (hS : Realizes g S) (c : Ctx) (hc : Good c)
    (a : Val (n+1)) (z) (h : Trace R S c (scale c a) z) :
    z = rep c (runRec f g (Fin.tail a) (a 0)) := by
  obtain ⟨r,hx,hz,he,localStep⟩ := h
  suffices ∀ t y, Dom c (rep c t) → Dom c y → Edge c r (rep c t) y →
      y = rep c (runRec f g (Fin.tail a) t) from this (a 0) z hx hz he
  intro t
  induction t with
  | zero =>
    intro y h0 hy hE
    rcases localStep _ _ h0 hy hE with ⟨_,base⟩ | ⟨i,j,hi,_,_,e,_⟩
    · exact hR.sound c hc (Fin.tail a) y base
    obtain ⟨u,rfl⟩ := hc.read i hi
    have := repInj hc.pos (e.trans (rep_succ c u).symm)
    omega
  | succ t ih =>
    intro y ht hy hE
    rcases localStep _ _ ht hy hE with ⟨e,_⟩ | ⟨i,j,hi,hj,hij,e,step⟩
    · have := repInj hc.pos (e.trans (rep_zero c).symm)
      omega
    obtain ⟨u,rfl⟩ := hc.read i hi
    have et := Nat.succ.inj (repInj hc.pos (e.trans (rep_succ c u).symm))
    subst u
    obtain rfl := ih j hi hj hij
    apply hS.sound c hc (push t (push (runRec f g (Fin.tail a) t) (Fin.tail a))) y
    rw [scale_push,scale_push]
    exact step

theorem traceComplete {R : Graph n} {S : Graph (n+2)} {f g}
    (hR : Realizes f R) (hS : Realizes g S) (a : Val (n+1)) :
    Eventually fun c ↦ Trace R S c (scale c a) (rep c (runRec f g (Fin.tail a) (a 0))) := by
  let b := Fin.tail a
  let u := runRec f g b
  let s := (range (a 0 + 1)).image (fun i ↦ (i, u i))
  have steps : Eventually fun c ↦ ∀ i : Fin (a 0 + 1),
      Dom c (rep c i) ∧ Dom c (rep c (u i)) ∧
      S c (scale c (push i.val (push (u i) b))) (rep c (u (i.val+1))) :=
    ev_all fun i ↦ (ev_dom i.val).and ((ev_dom (u i)).and (hS.complete _))
  apply ((ev_table s).and (steps.and (hR.complete b))).imp
  rintro c ⟨⟨r,hr⟩,hstep,hbase⟩
  have edge : ∀ i, i ≤ a 0 → Edge c r (rep c i) (rep c (u i)) := by
    intro i hi
    have hc := hstep ⟨i, Nat.lt_succ_of_le hi⟩
    exact (hr _ _ hc.1 hc.2.1).mpr
      ⟨(i,u i),mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩,rfl,rfl⟩
  have last := hstep ⟨a 0,Nat.lt_succ_self _⟩
  refine ⟨r,last.1,last.2.1,edge _ le_rfl,?_⟩
  intro x y hx hy hxy
  obtain ⟨p,hp,rfl,rfl⟩ := (hr _ _ hx hy).mp hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have lt := mem_range.mp hi
  cases i with
  | zero => exact .inl ⟨rep_zero c,hbase⟩
  | succ i =>
    obtain ⟨di,dj,step⟩ := hstep ⟨i,by omega⟩
    rw [scale_push,scale_push] at step
    exact .inr ⟨_,_,di,dj,edge i (by omega),rep_succ c i,step⟩

theorem graph_rec {f : Val n → ℕ} {g : Val (n+2) → ℕ} (hf : HasGraph f) (hg : HasGraph g) :
    HasGraph fun a : Val (n+1) ↦ runRec f g (Fin.tail a) (a 0) :=
  let ⟨R,hR⟩ := hf; let ⟨S,hS⟩ := hg
  ⟨Trace R S, traceExpr hR.expr hS.expr,traceSound hR hS, traceComplete hR hS⟩

open List.Vector

theorem ofFn_push (x) (a : Val n) : ofFn (push x a) = x ::ᵥ ofFn a := by
  apply List.Vector.ext
  intro i
  cases i using Fin.cases <;> simp [push]

theorem graph_pr {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    HasGraph fun a ↦ f (ofFn a) := by
  induction h with
  | zero =>
    refine ⟨fun c _ z ↦ z = c 0,?_,?_,?_⟩
    · intro k c a z hc _ hz; exact hz.term.eq (hc 0).term
    · exact fun c _ _ z e ↦ e.trans (rep_zero c).symm
    · exact fun _ ↦ ⟨0,fun c _ ↦ rep_zero c⟩
  | succ =>
    simp only [head_ofFn]
    refine ⟨fun _ a z ↦ z = quad (a 0),?_,?_,?_⟩
    · intro k c a z _ ha hz; exact hz.term.eq (dquad (ha 0))
    · exact fun c _ a z e ↦ e.trans (rep_succ c (a 0)).symm
    · exact fun a ↦ ⟨0,fun c _ ↦ rep_succ c (a 0)⟩
  | get i =>
    simp only [get_ofFn]
    exact ⟨fun _ a z ↦ z = a i, fun _ ha hz ↦ hz.term.eq (ha i).term,
      fun _ _ _ _ e ↦ e, fun _ ↦ ⟨0,fun _ _ ↦ rfl⟩⟩
  | comp g _ _ hf hg => exact graph_comp hf hg
  | @prec n f g _ _ hf hg =>
    simpa only [runRec,head_ofFn,tail_ofFn,ofFn_push] using! graph_rec hf hg

open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable

/-- A fixed primitive recursive two-argument bounded universal test. -/
def test (a : Val 2) := encode (evaln (a 0) (ofNat Code (a 1)) 0)

theorem graph_test : HasGraph test := by
  let f := fun a : List.Vector ℕ 2 ↦ encode (evaln a.head (ofNat Code a.tail.head) 0)
  have hf : Primrec f := Primrec.encode.comp (primrec_evaln.comp
    ((Primrec.vector_head.pair ((Primrec.ofNat Code).comp
      (Primrec.vector_head.comp Primrec.vector_tail))).pair (Primrec.const 0)))
  simpa only [f, head_ofFn,tail_ofFn] using! graph_pr (Nat.Primrec'.of_prim hf)

theorem test_iff (p : Code) : (∃ i, test ![i, encode p] ≠ 0) ↔ (eval p 0).Dom := by
  simp only [test, Matrix.cons_val_zero, Matrix.cons_val_one, ofNat_encode, eval_eq_rfindOpt,
    Nat.rfindOpt_dom]
  apply exists_congr
  intro i
  cases evaln i p 0 <;> simp

/-- A single fixed two-variable formula suffices. The free variables give the
scaled input and the scale. -/
def Accept (R : Graph 2) (v : Val 2) :=
  ∃ c : Ctx, Good c ∧ c 0 = v 1 ∧
    ∃ x z, Dom c x ∧ R c ![x,v 0] z ∧ ¬ z = c 0

theorem acceptExpr {R : Graph 2} (h : Express R) : D (Accept R) := by
  unfold Accept
  apply dv
  intro l r c hr hc
  change Vars c at hc
  apply D.and (dgood hc)
  apply D.and ((hc 0).term.eq (hr 1).term)
  apply de
  apply de
  have x := (vr (0 : Fin (l+1))).lift
  have z := vr (0 : Fin (l+2))
  apply D.and (ddom hc.lift.lift x)
  apply D.and _ (z.term.eq (hc 0).lift.lift.term).not
  apply h hc.lift.lift _ z
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact x
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (hr 0).lift.lift

theorem scale_two (c : Ctx) (i j) :
    scale c ![i,j] = ![rep c i,rep c j] := by
  funext a
  refine Fin.cases rfl (fun b ↦ ?_) a
  obtain rfl : b = 0 := Subsingleton.elim _ _
  rfl

theorem acceptIff (code : Coding) {R : Graph 2} (h : Realizes test R) (p : Code) :
    (∃ d, Accept R ![d * 4^(encode p), d]) ↔ (eval p 0).Dom := by
  rw [← test_iff]
  constructor
  · rintro ⟨d,c,hc,e,x,z,hx,hR,hz⟩
    change c 0 = d at e
    subst d
    obtain ⟨i,rfl⟩ := hc.read x hx
    have hz' := h.sound c hc ![i,encode p] z (by rw [scale_two]; exact hR)
    exact ⟨i,fun ht ↦ hz (hz'.trans (by rw [ht,rep_zero]))⟩
  · rintro ⟨i,hi⟩
    obtain ⟨m,b⟩ := (ev_dom i).and (h.complete ![i,encode p])
    obtain ⟨c,hc⟩ := richExists code m
    obtain ⟨hx,hR⟩ := b c hc
    rw [scale_two] at hR
    exact ⟨c 0,c,hc.good,rfl,rep c i,_,hx,hR,fun e ↦
      hi (repInj hc.good.pos (e.trans (rep_zero c).symm))⟩

def input : ℕ → Tm 2
  | 0 => .var 1
  | n+1 => .add (.add (input n) (input n)) (.add (input n) (input n))

theorem inputEval (v : Val 2) (n) : (input n).eval v = v 1 * 4^n := by
  induction n with
  | zero => simp [input,Tm.eval]
  | succ n ih => simp only [input,Tm.eval,ih,pow_succ,← Nat.mul_assoc]; omega

def sentence (p : Fm 2) (n : ℕ) : Fm 0 :=
  .ex (.ex (.conj (.eq (.var 0) (input n)) p))

theorem sentenceIff (p : Fm 2) (n) : Theory (sentence p n).num ↔
    ∃ d, p.eval ![d * 4^n,d] := by
  rw [theory_num]
  simp only [sentence,Fm.eval,Tm.eval,inputEval,Fin.cons_zero]
  apply exists_congr
  intro d
  have e : ∀ x : ℕ, Fin.cons x (Fin.cons d (Fin.elim0 : Val 0)) = ![x,d] := by
    intro x
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  simp [e]

def copyFour (x : ℕ) := Nat.pair 1 (Nat.pair (Nat.pair 1 (Nat.pair x x))
  (Nat.pair 1 (Nat.pair x x)))

theorem inputPrim : Primrec fun n ↦ (input n).num := by
  have q : Primrec fun x ↦ Nat.pair 1 (Nat.pair x x) :=
    Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp .id .id)
  have h : Primrec₂ (fun _ : ℕ ↦ copyFour) := ((q.comp q).comp Primrec.snd).to₂
  apply (Primrec.nat_rec₁ (input 0).num h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg copyFour ih

theorem sentencePrim (p : Fm 2) : Primrec fun n ↦ (sentence p n).num := by
  simp only [sentence,Fm.num]
  exact Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp (.const _)
    (Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp (.const _) inputPrim)) (.const _))))

end Interpretation

open Interpretation

/-- Effective reduction from the halting problem at input zero. -/
theorem reduction (code : ∀ s : Finset ℕ, ∃ d a b h t : ℕ, 0 < d ∧
    ∀ x : ℕ, Mark a b h t x ↔ ∃ i ∈ s, x = d * i) : ¬ ComputablePred Theory := by
  intro hyp
  obtain ⟨R,hR⟩ := graph_test
  obtain ⟨p,hp⟩ := acceptExpr hR.expr
  have comp : ComputablePred fun q : Nat.Partrec.Code ↦
      Theory (sentence p (Encodable.encode q)).num := by
    obtain ⟨d,h⟩ := hyp
    exact ⟨fun q ↦ d _,h.comp ((sentencePrim p).comp Primrec.encode).to_comp⟩
  apply ComputablePred.halting_problem 0
  exact comp.of_eq fun q ↦ (sentenceIff p _).trans
    ((exists_congr fun _ ↦ hp _).trans (acceptIff code hR q))

end TLMC.P00000000102
