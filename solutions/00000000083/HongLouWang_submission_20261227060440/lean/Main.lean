module

public import Mathlib

public section

/-! # A bound on sets of prime character degrees -/

noncomputable section
namespace TLMC.P00000000083
open Representation Module
open scoped Classical

variable {G : Type} [Group G]

/-- Complex characters with their degrees recorded separately. -/
def Ch (f : G → ℂ) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.character = f ∧ finrank ℂ V = n

/-- Irreducible complex characters. -/
def Irr (f : G → ℂ) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = f ∧ finrank ℂ V = n

variable {f g h : G → ℂ} {n m : ℕ}

theorem Irr.ch (a : Irr f n) : Ch f n :=
  let ⟨V, i, j, k, ρ, _, e, d⟩ := a
  ⟨V, i, j, k, ρ, e, d⟩

theorem Ch.deg (a : Ch f n) : f 1 = n :=
  let ⟨_, _, _, _, ρ, e, d⟩ := a
  (congrFun e.symm 1).trans ((char_one ρ).trans (congrArg Nat.cast d))

theorem Ch.unique (a : Ch f n) (b : Ch f m) : n = m :=
  Nat.cast_injective (R := ℂ) (a.deg.symm.trans b.deg)

theorem Irr.pos (a : Irr f n) : 0 < n := by
  obtain ⟨V, i, j, k, ρ, r, rfl, rfl⟩ := a
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  exact ρ.asModuleEquiv.finrank_eq ▸ finrank_pos (R := ℂ) (M := ρ.asModule)

def rev (f : G → ℂ) (x : G) := f x⁻¹

@[simp] theorem rev_rev (f : G → ℂ) : rev (rev f) = f := funext fun x ↦ by simp [rev]

theorem oneCh : Ch (1 : G → ℂ) 1 :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, trivial ℂ G ℂ,
    funext fun x ↦ by simp [character, Representation.trivial], finrank_self ℂ⟩

theorem zeroCh : Ch (0 : G → ℂ) 0 :=
  ⟨Fin 0 → ℂ, inferInstance, inferInstance, inferInstance, trivial ℂ G (Fin 0 → ℂ),
    funext fun x ↦ by simp [character, Representation.trivial], by simp⟩

theorem Ch.add (a : Ch f n) (b : Ch g m) : Ch (f + g) (n + m) := by
  obtain ⟨V, i, j, k, ρ, rfl, rfl⟩ := a
  obtain ⟨W, l, o, p, σ, rfl, rfl⟩ := b
  exact ⟨V × W, inferInstance, inferInstance, inferInstance, ρ.prod σ,
    funext fun x ↦ LinearMap.trace_prodMap' (ρ x) (σ x), finrank_prod ..⟩

theorem Ch.mul (a : Ch f n) (b : Ch g m) : Ch (f * g) (n * m) := by
  obtain ⟨V, i, j, k, ρ, rfl, rfl⟩ := a
  obtain ⟨W, l, o, p, σ, rfl, rfl⟩ := b
  exact ⟨_, inferInstance, inferInstance, inferInstance, ρ.tprod σ, char_tensor ρ σ,
    Module.finrank_tensorProduct ..⟩

theorem Ch.dual (a : Ch f n) : Ch (rev f) n := by
  obtain ⟨V, i, j, k, ρ, rfl, rfl⟩ := a
  exact ⟨_, inferInstance, inferInstance, inferInstance, ρ.dual, funext (char_dual ρ),
    Subspace.dual_finrank_eq⟩

theorem Ch.res (a : Ch f n) (H : Subgroup G) : Ch (fun x : H ↦ f x) n :=
  let ⟨V, i, j, k, ρ, e, d⟩ := a
  ⟨V, i, j, k, ρ.comp H.subtype, funext fun x ↦ congrFun e x, d⟩

theorem Ch.zero (a : Ch f 0) : f = 0 := by
  obtain ⟨V, i, j, k, ρ, rfl, d⟩ := a
  have := finrank_zero_iff.mp d
  exact funext fun x ↦
    (congrArg (LinearMap.trace ℂ V) (Subsingleton.elim (ρ x) 0)).trans (map_zero _)

variable [Fintype G]

/-- Split a positive character by an invariant direct sum. -/
theorem Ch.split (a : Ch f n) (d : 0 < n) (b : ¬ Irr f n) :
    ∃ (g h : G → ℂ) (r s : ℕ), Ch g r ∧ Ch h s ∧ 0 < r ∧ 0 < s ∧ f = g + h ∧ n = r + s := by
  obtain ⟨V, i, j, k, ρ, rfl, rfl⟩ := a
  have vt : Nontrivial V := finrank_pos_iff.mp d
  have nt : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun e ↦ bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e)⟩
  have bad : ¬ ∀ p : Subrepresentation ρ, p = ⊥ ∨ p = ⊤ :=
    fun t ↦ b ⟨V, i, j, k, ρ, ⟨t⟩, rfl, rfl⟩
  obtain ⟨p, hp⟩ := not_forall.mp bad
  obtain ⟨q, hq⟩ := exists_isCompl p
  have hc : IsCompl p.toSubmodule q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hq.inf_eq_bot),
     codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hq.sup_eq_top)⟩
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  have eq : ρ.character = p.toRepresentation.character + q.toRepresentation.character := by
    funext x
    let u := (p.toRepresentation x).prodMap (q.toRepresentation x)
    have he : e.conj u = ρ x := by
      apply LinearMap.ext
      intro v
      obtain ⟨⟨w, z⟩, rfl⟩ := e.surjective v
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      exact (map_add (ρ x) (w : V) (z : V)).symm
    exact (congrArg (LinearMap.trace ℂ V) he.symm).trans ((LinearMap.trace_conj' u e).trans
      (LinearMap.trace_prodMap' _ _))
  have pa : Ch p.toRepresentation.character (finrank ℂ p.toSubmodule) :=
    ⟨_, inferInstance, inferInstance, inferInstance, p.toRepresentation, rfl, rfl⟩
  have qa : Ch q.toRepresentation.character (finrank ℂ q.toSubmodule) :=
    ⟨_, inferInstance, inferInstance, inferInstance, q.toRepresentation, rfl, rfl⟩
  have pp : p.toSubmodule ≠ ⊥ := fun h ↦ hp (.inl (Subrepresentation.toSubmodule_injective h))
  have qp : q.toSubmodule ≠ ⊥ := fun h ↦ hp (.inr (Subrepresentation.toSubmodule_injective
    (show p.toSubmodule = ⊤ by simpa [h] using hc.sup_eq_top)))
  exact ⟨_, _, _, _, pa, qa, finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr pp),
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr qp), eq,
    Ch.unique ⟨V, i, j, k, ρ, eq, rfl⟩ (pa.add qa)⟩

/-- The character pairing, with inversion in the second variable. -/
def ip (f g : G → ℂ) : ℂ := (Nat.card G : ℂ)⁻¹ * ∑ x, f x * g x⁻¹

theorem comm (f g : G → ℂ) : ip f g = ip g f :=
  congrArg ((Nat.card G : ℂ)⁻¹ * ·) (Fintype.sum_equiv (_root_.Equiv.inv G)
    (fun x ↦ f x * g x⁻¹) (fun x ↦ g x * f x⁻¹) fun x ↦ by simp [mul_comm])

theorem plus (f g h : G → ℂ) : ip (f + g) h = ip f h + ip g h := by
  simp [ip, add_mul, Finset.sum_add_distrib, mul_add]

theorem move (f g h : G → ℂ) : ip (f * g) h = ip f (rev g * h) := by
  simp [ip, rev, mul_assoc]

theorem normMul (f g : G → ℂ) : ip (f * g) (f * g) = ip (f * rev f) (g * rev g) := by
  unfold ip
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.mul_apply, rev, inv_inv]; ring

theorem Irr.orth (a : Irr f n) (b : Irr g m) : ip f g = if f = g then 1 else 0 := by
  obtain ⟨V, i, j, k, ρ, u, rfl, rfl⟩ := a
  obtain ⟨W, l, o, p, σ, v, rfl, rfl⟩ := b
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  by_cases e : ρ.character = σ.character
  · rw [ite_eq_left e, e]
    simpa [ip, Nonempty.intro (Representation.Equiv.refl σ)] using char_orthonormal σ σ
  · have h : ¬ Nonempty (σ.Equiv ρ) := fun ⟨t⟩ ↦ e (char_iso t).symm
    simpa [ip, e, h] using char_orthonormal ρ σ

theorem Irr.norm (a : Irr f n) : ip f f = 1 := (a.orth a).trans (ite_eq_left rfl)

theorem Ch.integral (a : Ch f n) (b : Ch g m) : ∃ t : ℕ, ip f g = t := by
  obtain ⟨V, i, j, k, ρ, rfl, rfl⟩ := a
  obtain ⟨W, l, o, p, σ, rfl, rfl⟩ := b
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  exact ⟨_, card_inv_mul_sum_char_mul_char_eq_finrank σ ρ⟩

theorem plusR (f g h : G → ℂ) : ip f (g + h) = ip f g + ip f h := by
  rw [comm, plus, comm g, comm h]

@[simp] theorem ipZero (f : G → ℂ) : ip 0 f = 0 := by simp [ip]

theorem Ch.linear (a : Ch f 1) : Irr f 1 := by
  by_contra b
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := a.split one_pos b
  omega

theorem oneI : Irr (1 : G → ℂ) 1 := oneCh.linear

theorem Ch.part (a : Ch f n) (d : 0 < n) :
    ∃ (g : G → ℂ) (m : ℕ), Irr g m ∧ ip f g ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases b : Irr f n
    · exact ⟨_, _, b, by rw [b.norm]; simp⟩
    obtain ⟨g, h, r, s, u, v, hr, hs, rfl, rfl⟩ := a.split d b
    obtain ⟨t, l, w, ne⟩ := ih r (by omega) u hr
    obtain ⟨i, ei⟩ := u.integral w.ch
    obtain ⟨j, ej⟩ := v.integral w.ch
    refine ⟨_, _, w, ?_⟩
    rw [plus, ei, ej, ← Nat.cast_add]
    have : i ≠ 0 := by simpa [ei] using ne
    exact Nat.cast_ne_zero.mpr (by omega)

/-- Remove one copy of an irreducible constituent. -/
theorem Ch.peel (a : Ch f n) (b : Irr g m) (e : ip f g ≠ 0) :
    ∃ h s, Ch h s ∧ f = g + h ∧ n = m + s := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases d : n = 0
    · subst n
      simp [a.zero] at e
    by_cases t : Irr f n
    · have eq : f = g := by by_contra ne; simp [t.orth b, ne] at e
      subst g
      exact ⟨_, _, zeroCh, (add_zero _).symm, (a.unique b.ch).trans (Nat.add_zero _).symm⟩
    obtain ⟨u, v, r, s, hu, hv, hr, hs, rfl, rfl⟩ := a.split (Nat.pos_of_ne_zero d) t
    by_cases q : ip u g = 0
    · rw [plus, q, zero_add] at e
      obtain ⟨w, k, hw, rfl, eq⟩ := ih s (by omega) hv e
      exact ⟨_, _, hu.add hw, add_left_comm .., by omega⟩
    · obtain ⟨w, k, hw, rfl, eq⟩ := ih r (by omega) hu q
      exact ⟨_, _, hw.add hv, add_assoc .., by omega⟩

theorem Ch.bound (a : Ch f n) (b : Irr g m) (e : ip f g ≠ 0) : m ≤ n := by
  obtain ⟨_, _, _, _, eq⟩ := a.peel b e
  omega

theorem Ch.normPos (a : Ch f n) (d : 0 < n) : ∃ t : ℕ, ip f f = ↑t + 1 := by
  obtain ⟨g, m, b, e⟩ := a.part d
  obtain ⟨h, s, c, rfl, _⟩ := a.peel b e
  obtain ⟨i, ei⟩ := c.integral b.ch
  obtain ⟨j, ej⟩ := c.integral c
  exact ⟨i + i + j, by rw [plus, plusR, plusR, b.norm, comm g h, ei, ej]; push_cast; ring⟩

theorem Ch.simple (a : Ch f n) (e : ip f f = 1) : Irr f n := by
  by_contra b
  by_cases d : n = 0
  · subst n
    simp [a.zero] at e
  obtain ⟨u, v, r, s, hu, hv, hr, hs, rfl, _⟩ := a.split (Nat.pos_of_ne_zero d) b
  obtain ⟨i, ei⟩ := hu.normPos hr
  obtain ⟨j, ej⟩ := hv.normPos hs
  obtain ⟨k, ek⟩ := hu.integral hv
  rw [plus, plusR, plusR, ei, ej, comm v u, ek] at e
  have e' : i + 1 + k + (k + (j + 1)) = 1 := by exact_mod_cast e
  omega

theorem Irr.dual (a : Irr f n) : Irr (rev f) n :=
  a.ch.dual.simple (by simpa [ip, rev, mul_comm] using a.norm)

theorem adj (f : G → ℂ) : ip (f * rev f) 1 = ip f f := by simp [ip, rev]

theorem Irr.twist (a : Irr f n) (b : Ch g 1) : Irr (g * f) n := by
  apply Ch.simple (show Ch (g * f) n by simpa using b.mul a.ch)
  have e : g * rev g = 1 := by
    obtain ⟨h, s, c, eq, d⟩ := (b.mul b.dual).peel oneI (by rw [adj, b.linear.norm]; simp)
    have : s = 0 := by omega
    subst s
    simpa [c.zero] using eq
  rw [normMul, e, comm, adj, a.norm]

omit [Fintype G] in
theorem Ch.hom (a : Ch f 1) : ∀ x y, f (x * y) = f x * f y := by
  obtain ⟨V, i, j, k, ρ, rfl, d⟩ := a
  have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
  have dim : finrank ℂ (V →ₗ[ℂ] V) = 1 := by rw [finrank_linearMap ℂ ℂ, d, one_mul]
  have scal := (finrank_eq_one_iff_of_ne_zero' (1 : V →ₗ[ℂ] V) one_ne_zero).mp dim
  intro x y
  obtain ⟨c, hc⟩ := scal (ρ x)
  simp [character, map_mul, ← hc, d]

omit [Fintype G] in
theorem Ch.inv (a : Ch f 1) (x : G) : f x * f x⁻¹ = 1 := by
  rw [← a.hom, mul_inv_cancel, a.deg, Nat.cast_one]

omit [Fintype G] in
theorem Ch.cancel (a : Ch f 1) : f * rev f = 1 := funext a.inv

omit [Fintype G] in
def twistRep {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (b : Ch g 1) : Representation ℂ G V where
  toFun x := g x • ρ x
  map_one' := by simp [b.deg]
  map_mul' x y := by simp [b.hom, mul_smul]; exact smul_comm ..

/-- Comparing determinants of equivalent representations controls a self-twist. -/
theorem Irr.power (a : Irr f n) (b : Ch g 1) (e : g * f = f) (x : G) : g x ^ n = 1 := by
  obtain ⟨V, i, j, k, ρ, u, rfl, rfl⟩ := a
  let σ := twistRep ρ b
  have ce : σ.character = ρ.character := by
    rw [← e]
    exact funext fun y ↦ map_smul (LinearMap.trace ℂ V) (g y) (ρ y)
  have t : Irr ρ.character (finrank ℂ V) := ⟨V, i, j, k, ρ, u, rfl, rfl⟩
  have := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  have he : finrank ℂ (IntertwiningMap ρ σ) = 1 := by
    have eq := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
    rw [ce] at eq
    exact_mod_cast eq.symm.trans t.norm
  obtain ⟨φ, ne⟩ := finrank_pos_iff_exists_ne_zero (R := ℂ) |>.mp (by omega :
    0 < finrank ℂ (IntertwiningMap ρ σ))
  have inj := (IsIrreducible.injective_or_eq_zero φ).resolve_right ne
  let ψ := IntertwiningMap.ofBijective φ
    ⟨inj, (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).mp inj⟩
  have eq : LinearMap.det (g x • ρ x) = LinearMap.det (ρ x) := by
    change LinearMap.det (σ x) = _
    rw [← ψ.conj_apply_self x]
    exact LinearMap.det_conj (ρ x) ψ.toLinearEquiv
  rw [LinearMap.det_smul] at eq
  exact mul_right_cancel₀ ((Group.isUnit x).map ρ |>.map LinearMap.det).ne_zero
    (eq.trans (one_mul _).symm)

theorem Irr.same (a : Irr f n) (b : Irr g m) (e : ip f g ≠ 0) : f = g := by
  by_contra ne
  simp [a.orth b, ne] at e

theorem Irr.off (a : Irr f n) (b : Irr g m) (e : n ≠ m) : ip f g = 0 := by
  have ne : f ≠ g := fun eq ↦ e (a.ch.unique (eq.symm ▸ b.ch))
  simp [a.orth b, ne]

/-- Every constituent of a tensor product satisfies the reciprocal dimension bound. -/
theorem reciprocal (a : Ch f n) (b : Irr g m) (c : Ch h r) (e : ip (f * g) h ≠ 0) :
    m ≤ n * r := by
  rw [mul_comm, move, comm] at e
  exact (a.dual.mul c).bound b e

theorem Ch.member (a : Ch f n) (b : Irr g m) : ip (g + f) g ≠ 0 := by
  obtain ⟨t, et⟩ := a.integral b.ch
  rw [plus, b.norm, et, ← Nat.cast_one (R := ℂ), ← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (by omega)

theorem Ch.small (a : Ch f n) (d : n = 2 ∨ n = 3) (b : ¬ Irr f n) :
    ∃ g : G → ℂ, Ch g 1 ∧ ip f g ≠ 0 := by
  obtain ⟨g, h, r, s, u, v, hr, hs, rfl, eq⟩ := a.split (by omega) b
  rcases (show r = 1 ∨ s = 1 by omega) with rfl | rfl
  · exact ⟨_, u, v.member u.linear⟩
  · exact ⟨_, v, by rw [add_comm]; exact u.member v.linear⟩

/-- The hypothesis on all degrees used in the obstruction. -/
def PrimeDegrees (G : Type) [Group G] : Prop :=
  ∀ {f : G → ℂ} {n : ℕ}, Irr f n → n = 1 ∨ Nat.Prime n

/-- A degree two forces a self-twist in degree two or three. -/
theorem selfTwist (P : PrimeDegrees G) (a : Irr f 2) :
    ∃ (x l : G → ℂ) (p : ℕ), (p = 2 ∨ p = 3) ∧ Irr x p ∧ Ch l 1 ∧ l ≠ 1 ∧ l * x = x := by
  obtain ⟨u, r, b, eq, d⟩ := (a.ch.mul a.ch.dual).peel oneI (by rw [adj, a.norm]; simp)
  have : r = 3 := by omega
  subst r
  have z : ip u 1 = 0 := by
    have e := adj f
    rw [eq, plus, oneI.norm, a.norm] at e
    exact add_left_cancel (e.trans (add_zero 1).symm)
  by_cases t : Irr u 3
  · have e : ip (u * f) f ≠ 0 := by
      rw [move, mul_comm (rev f), eq, plusR, z, t.norm, zero_add]
      exact one_ne_zero
    obtain ⟨v, s, c, eqv, ds⟩ := (b.mul a.ch).peel a e
    have : s = 4 := by omega
    subst s
    have red : ¬ Irr v 4 := fun hv ↦ (by decide : ¬ (4 = 1 ∨ Nat.Prime 4)) (P hv)
    have low : ∀ w k, Ch w k → ip v w ≠ 0 → 2 ≤ k := by
      intro w k hw he
      by_cases hk : k = 0
      · subst k
        rw [hw.zero, comm, ipZero] at he
        contradiction
      by_contra! lt
      have : k = 1 := by omega
      subst k
      have ne : ip (f * u) w ≠ 0 := by
        rw [mul_comm, eqv, plus, a.off hw.linear (by decide), zero_add]; exact he
      have := reciprocal a.ch t hw ne
      omega
    obtain ⟨v₁, v₂, k, j, c₁, c₂, hk, hj, ev, ds⟩ := c.split (by decide) red
    have lo₁ : 2 ≤ k := by
      by_contra! lt
      have : k = 1 := by omega
      subst k
      exact absurd (low v₁ 1 c₁ (by rw [ev]; exact c₂.member c₁.linear)) (by decide)
    have lo₂ : 2 ≤ j := by
      by_contra! lt
      have : j = 1 := by omega
      subst j
      exact absurd (low v₂ 1 c₂ (by rw [ev, add_comm]; exact c₁.member c₂.linear)) (by decide)
    have : k = 2 := by omega
    subst k
    obtain ⟨w, k, cw, ew⟩ := c₁.part (by decide)
    have ew' : ip v w ≠ 0 := by
      obtain ⟨h, s, ch, eh, _⟩ := c₁.peel cw ew
      rw [ev, eh, add_assoc]
      exact (ch.add c₂).member cw
    have := low w k cw.ch ew'
    have := c₁.bound cw ew
    have : k = 2 := by omega
    subst k
    have ne : w ≠ f := by
      rintro rfl
      have E := move u w w
      rw [eqv, plus, cw.norm, mul_comm (rev w), eq, plusR, z, t.norm] at E
      exact ew' (by linear_combination E)
    have E : ip (w * rev f) u ≠ 0 := by
      rw [move, rev_rev, mul_comm f, eqv, plusR, cw.orth a, ite_eq_right ne, zero_add, comm]
      exact ew'
    obtain ⟨l, i, cl, el, di⟩ := (cw.ch.mul a.ch.dual).peel t E
    have : i = 1 := by omega
    subst i
    have wl : w = l * f := by
      apply cw.same (a.twist cl)
      rw [mul_comm l, ← rev_rev f, ← move, el, add_comm]
      exact b.member cl.linear
    have nl : l ≠ 1 := fun h ↦ ne (by simpa [h] using wl)
    refine ⟨u, l, 3, .inr rfl, t, cl, nl, ?_⟩
    rw [wl, mul_assoc, eq, mul_add, mul_one, add_comm u] at el
    exact add_left_cancel el
  · obtain ⟨l, c, ne⟩ := b.small (.inr rfl) t
    have nl : l ≠ 1 := fun h ↦ ne (by rw [h, z])
    refine ⟨f, l, 2, .inl rfl, a, c, nl, ?_⟩
    apply (a.twist c).same a
    rw [comm, mul_comm l, ← rev_rev f, ← move, rev_rev, eq, plus,
      oneI.orth c.linear, ite_eq_right (Ne.symm nl), zero_add]
    exact ne

/-- The kernel of a linear character. -/
def kerL (b : Ch g 1) : Subgroup G where
  carrier := {x | g x = 1}
  one_mem' := b.deg.trans Nat.cast_one
  mul_mem' {x y} hx hy := (b.hom x y).trans (by rw [show g x = 1 from hx, one_mul]; exact hy)
  inv_mem' {x} hx := by simpa [show g x = 1 from hx] using b.inv x

abbrev res (H : Subgroup G) (f : G → ℂ) : H → ℂ := fun x ↦ f x

/-- The sum of the powers of the twisting character, for orders two and three. -/
def weight (p : ℕ) (l : G → ℂ) := if p = 2 then 1 + l else 1 + l + rev l

variable {l x y : G → ℂ} {p q : ℕ}

omit [Fintype G] in
theorem wt (hp : p = 2 ∨ p = 3) (b : Ch l 1) (pw : ∀ a, l a ^ p = 1) (a : G) :
    weight p l a = if a ∈ kerL b then (p : ℂ) else 0 := by
  change _ = if l a = 1 then _ else _
  have h := pw a
  have i := b.inv a
  rcases hp with rfl | rfl
  · simp only [weight, ↓reduceIte, Pi.add_apply, Pi.one_apply]
    split
    · next e => rw [e]; norm_num
    · next e => exact mul_left_cancel₀ (sub_ne_zero.mpr e) (by linear_combination h)
  · have he : l a⁻¹ = l a ^ 2 := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one i)
      rw [i, ← pow_succ', h]
    simp only [weight, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Pi.add_apply, Pi.one_apply, rev, he]
    split
    · next e => rw [e]; norm_num
    · next e => exact mul_left_cancel₀ (sub_ne_zero.mpr e) (by linear_combination h)

theorem weighted (hp : p = 2 ∨ p = 3) (b : Ch l 1) (pw : ∀ a, l a ^ p = 1)
    (f g : G → ℂ) : ip (weight p l * f) g =
      (Nat.card G : ℂ)⁻¹ * (p * (Nat.card (kerL b) : ℂ)) *
        ip (res (kerL b) f) (res (kerL b) g) := by
  let H := kerL b
  have eq : ∑ a : G, (weight p l * f) a * g a⁻¹ =
      (p : ℂ) * ∑ a : H, f a * g (a : G)⁻¹ := by
    rw [← Finset.sum_subtype (p := fun a ↦ a ∈ H) (Finset.univ.filter (· ∈ H))
      (by simp) (fun a ↦ f a * g a⁻¹), Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Pi.mul_apply, wt hp b pw, H]; split <;> simp [mul_assoc]
  unfold ip
  rw [eq]
  change _ = _ * ((Nat.card H : ℂ)⁻¹ * ∑ a : H, f a * g (a : G)⁻¹)
  have nz : (Nat.card H : ℂ) ≠ 0 := NeZero.ne _
  change _ = (Nat.card G : ℂ)⁻¹ * (p * (Nat.card H : ℂ)) * _
  field_simp

theorem restrictFormula (hp : p = 2 ∨ p = 3) (b : Ch l 1) (nl : l ≠ 1)
    (pw : ∀ a, l a ^ p = 1) (f g : G → ℂ) :
    ip (res (kerL b) f) (res (kerL b) g) = ip (weight p l * f) g := by
  have nr : rev l ≠ 1 := fun e ↦ nl (by simpa [e] using b.cancel)
  have e := weighted hp b pw 1 1
  have u : ip (weight p l * 1) 1 = 1 := by
    simp only [mul_one, weight]
    split <;> simp [plus, oneI.norm, b.linear.orth oneI, b.linear.dual.orth oneI, nl, nr]
  rw [u, show res (kerL b) (1 : G → ℂ) = 1 from rfl, oneI.norm, mul_one] at e
  rw [weighted hp b pw, ← e, one_mul]

theorem twistOrder (hp : p = 2 ∨ p = 3) (b : Ch l 1) (nl : l ≠ 1)
    (pw : ∀ a, l a ^ p = 1) (a : Irr y q) (eq : l * y = y) : p ∣ q := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp nl
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  exact (orderOf_eq_prime (pw u) hu) ▸ orderOf_dvd_of_pow_eq_one (a.power b eq u)

theorem stays (hp : p = 2 ∨ p = 3) (b : Ch l 1) (nl : l ≠ 1)
    (pw : ∀ a, l a ^ p = 1) (a : Irr y q) (nd : ¬ p ∣ q) : Irr (res (kerL b) y) q := by
  have ne : l * y ≠ y := fun e ↦ nd (twistOrder hp b nl pw a e)
  have nr : rev l * y ≠ y := fun e ↦ ne (by
    have h := congrArg (l * ·) e
    rwa [← mul_assoc, b.cancel, one_mul, eq_comm] at h)
  apply (a.ch.res (kerL b)).simple
  rw [restrictFormula hp b nl pw, weight]
  split <;> simp [add_mul, plus, a.norm, (a.twist b).orth a, (a.twist b.dual).orth a, ne, nr]

theorem splits (hp : p = 2 ∨ p = 3) (b : Ch l 1) (nl : l ≠ 1)
    (pw : ∀ a, l a ^ p = 1) (a : Irr x p) (eq : l * x = x) :
    ip (res (kerL b) x) (res (kerL b) x) = p := by
  have er : rev l * x = x := by
    have h := congrArg (rev l * ·) eq
    rwa [← mul_assoc, mul_comm (rev l), b.cancel, one_mul, eq_comm] at h
  rw [restrictFormula hp b nl pw]
  rcases hp with rfl | rfl <;> norm_num [weight, add_mul, plus, eq, er, a.norm]

/-- A character of degree and squared norm both equal to two or three is a sum
of distinct linear characters. Keep the first two and the possible third. -/
theorem lines (hp : p = 2 ∨ p = 3) (c : Ch f p) (e : ip f f = p) :
    ∃ u v : G → ℂ, Ch u 1 ∧ Ch v 1 ∧ u ≠ v ∧
      ((p = 2 ∧ f = u + v) ∨ (p = 3 ∧ ∃ w, Ch w 1 ∧ f = u + (v + w))) := by
  have bad : ¬ Irr f p := fun a ↦ by
    have := e.symm.trans a.norm
    rcases hp with rfl | rfl <;> norm_num at this
  obtain ⟨u, a, ha⟩ := c.small hp bad
  obtain ⟨v, n, b, rfl, d⟩ := c.peel a.linear ha
  rw [plus, plusR, plusR, a.linear.norm, comm v u] at e
  rcases hp with rfl | rfl
  · have : n = 1 := by omega
    subst n
    refine ⟨_, _, a, b, ?_, .inl ⟨rfl, rfl⟩⟩
    rintro rfl
    rw [a.linear.norm] at e
    norm_num at e
  · have : n = 2 := by omega
    subst n
    have red : ¬ Irr v 2 := fun t ↦ by
      rw [t.norm, a.linear.off t (by decide)] at e
      norm_num at e
    obtain ⟨w, z, i, j, hw, hz, hi, hj, rfl, dij⟩ := b.split (by decide) red
    have : i = 1 := by omega
    subst i
    have : j = 1 := by omega
    subst j
    refine ⟨_, _, a, hw, ?_, .inr ⟨rfl, _, hz, rfl⟩⟩
    rintro rfl
    rw [plusR, plus, plusR, plusR, a.linear.norm, hz.linear.norm, comm z u,
      a.linear.orth hz.linear] at e
    split at e <;> norm_num at e

theorem overlap (a : Irr f n) (b : Irr g m) : ip f g = 0 ∨ ip f g = 1 := by
  rw [a.orth b]
  split <;> simp

/-- The restriction pairing with a constituent of a fixed product is multiplied by p. -/
theorem scaled (hp : p = 2 ∨ p = 3) (b : Ch l 1) (nl : l ≠ 1)
    (pw : ∀ a, l a ^ p = 1) (fix : l * f = f) (g : G → ℂ) :
    ip (res (kerL b) f) (res (kerL b) g) = p * ip f g := by
  have er : rev l * f = f := by
    have h := congrArg (rev l * ·) fix
    rwa [← mul_assoc, mul_comm (rev l), b.cancel, one_mul, eq_comm] at h
  rw [restrictFormula hp b nl pw]
  rcases hp with rfl | rfl <;> norm_num [weight, add_mul, plus, fix, er] <;> ring

/-- Pairing a sum of p twists with an irreducible can reach a nonzero multiple
of p only if every twist agrees with it. -/
theorem saturate (a : Irr y q) (z : Irr g m) {u v : G → ℂ} (hu : Ch u 1) (hv : Ch v 1)
    (shape : (p = 2 ∧ f = u + v) ∨ (p = 3 ∧ ∃ w, Ch w 1 ∧ f = u + (v + w)))
    {k : ℕ} (hk : k ≠ 0) (e : ip (f * y) g = (p : ℂ) * k) : u * y = v * y := by
  suffices h : ip (u * y) g ≠ 0 ∧ ip (v * y) g ≠ 0 from
    ((a.twist hu).same z h.1).trans ((a.twist hv).same z h.2).symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, w, hw, rfl⟩
  · rw [add_mul, plus] at e
    rcases overlap (a.twist hu) z with h|h <;> rcases overlap (a.twist hv) z with i|i <;>
      rw [h, i] at e <;> simp [h, i] <;> norm_cast at e <;> omega
  · simp only [add_mul, plus] at e
    rcases overlap (a.twist hu) z with h|h <;> rcases overlap (a.twist hv) z with i|i <;>
      rcases overlap (a.twist hw) z with j|j <;> rw [h, i, j] at e <;> simp [h, i] <;>
      norm_cast at e <;> omega

/-- A large prime degree forces the two specified twists on the kernel to agree. -/
theorem force (P : PrimeDegrees G) (hp : p = 2 ∨ p = 3) (a : Irr x p) (b : Ch l 1)
    (nl : l ≠ 1) (fix : l * x = x) (c : Irr y q) (hq : 9 < q)
    {u v : kerL b → ℂ} (hu : Ch u 1) (hv : Ch v 1)
    (shape : (p = 2 ∧ res (kerL b) x = u + v) ∨
      (p = 3 ∧ ∃ w, Ch w 1 ∧ res (kerL b) x = u + (v + w))) :
    u * res (kerL b) y = v * res (kerL b) y := by
  have pw := a.power b fix
  have np : p ≠ 1 := by omega
  have nd : ∀ {z : G → ℂ} {r : ℕ}, Irr z r → p < r → ¬ p ∣ r := by
    intro z r t lt dv
    have pr := (P t).resolve_left (by omega)
    exact lt.ne' ((pr.dvd_iff_eq np).mp dv)
  have prod := a.ch.mul c.ch
  obtain ⟨z, r, t, ne⟩ := prod.part (Nat.mul_pos a.pos c.pos)
  have low := reciprocal a.ch c t.ch ne
  have lt : p < r := by rcases hp with rfl | rfl <;> omega
  obtain ⟨k, ek⟩ := prod.integral t.ch
  have hk : k ≠ 0 := fun h ↦ ne (by simp [ek, h])
  have ef : l * (x * y) = x * y := by rw [← mul_assoc, fix]
  have e := scaled hp b nl pw ef z
  rw [ek] at e
  exact saturate (stays hp b nl pw c (nd c (by omega))) (stays hp b nl pw t (nd t lt))
    hu hv shape hk e

/-- No finite group with only prime nonlinear degrees realizes 2, 11 and 13. -/
theorem obstruction (P : PrimeDegrees G) (a : Irr f 2) (c : Irr g 11) (d : Irr h 13) : False := by
  obtain ⟨x, l, p, hp, t, b, nl, fix⟩ := selfTwist P a
  have pw := t.power b fix
  obtain ⟨u, v, hu, hv, ne, shape⟩ := lines hp (t.ch.res (kerL b)) (splits hp b nl pw t fix)
  have powerBoth : ∀ {y : G → ℂ} {q : ℕ}, Irr y q → 9 < q → (¬ p ∣ q) →
      ∀ s, (rev v * u) s ^ q = 1 := by
    intro y q cy hq nd
    have e := force P hp t b nl fix cy hq hu hv shape
    apply (stays hp b nl pw cy nd).power (show Ch (rev v * u) 1 from hv.dual.mul hu)
    rw [mul_assoc, e, ← mul_assoc, mul_comm (rev v), hv.cancel, one_mul]
  have e : rev v * u = 1 := by
    funext s
    have e₁ := powerBoth c (by decide) (by rcases hp with rfl|rfl <;> decide) s
    have e₂ := powerBoth d (by decide) (by rcases hp with rfl|rfl <;> decide) s
    have h₁ := orderOf_dvd_of_pow_eq_one e₁
    have h₂ := orderOf_dvd_of_pow_eq_one e₂
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (show _ ∣ 1 from Nat.dvd_gcd h₁ h₂))
  have e' := congrArg (v * ·) e
  rw [← mul_assoc, hv.cancel, one_mul, mul_one] at e'
  exact ne e'

/-- Degrees of the irreducible complex characters, ignoring multiplicity. -/
def degrees (G : Type) [Group G] : Set ℕ := {n | ∃ f : G → ℂ, Irr f n}

/-- The first k primes, with the degree one adjoined. -/
def target (k : ℕ) : Set ℕ := insert 1 (Nat.nth Nat.Prime '' Set.Iio k)

def Realized (k : ℕ) : Prop := ∃ (G : Type) (_ : Group G) (_ : Fintype G), degrees G = target k

theorem bound {k : ℕ} (a : Realized k) : k < 6 := by
  by_contra! hk
  obtain ⟨G, i, j, e⟩ := a
  have P : PrimeDegrees G := by
    intro f n t
    have hn : n ∈ degrees G := ⟨f, t⟩
    rw [e] at hn
    rcases hn with h|⟨m, _, rfl⟩
    · exact .inl h
    · exact .inr (Nat.prime_nth_prime m)
  have get : ∀ i < 6, ∃ f : G → ℂ, Irr f (Nat.nth Nat.Prime i) := by
    intro i hi
    change Nat.nth Nat.Prime i ∈ degrees G
    rw [e]
    exact .inr ⟨i, lt_of_lt_of_le hi hk, rfl⟩
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    have eq : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← eq, Nat.nth_count (by decide : Nat.Prime 13)]
  obtain ⟨f, t⟩ := get 0 (by decide)
  obtain ⟨g, u⟩ := get 4 (by decide)
  obtain ⟨h, v⟩ := get 5 (by decide)
  rw [Nat.nth_prime_zero_eq_two] at t
  rw [Nat.nth_prime_four_eq_eleven] at u
  rw [h13] at v
  exact obstruction P t u v

/-- Negation of conjecture 00000000083. -/
theorem main : ¬ Set.Infinite {k : ℕ | Realized k} :=
  fun hi ↦ hi ((Set.finite_Iio 6).subset fun _ hk ↦ bound hk)

end TLMC.P00000000083
