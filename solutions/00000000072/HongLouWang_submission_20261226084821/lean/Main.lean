module

public import Mathlib
public import Index
public import Spread
public import Moment

@[expose] public section

/-! Failure of a normalized full-cokernel law for a fixed balanced entry distribution. -/

open Matrix Finset Filter Topology
open scoped Classical

namespace TLMC.P00000000072
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Coker {n : ℕ} (M : Mat n) := (Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin

/-- A single independent uniform draw, or a uniform draw of a vector of entries. -/
def avg {α : Type} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

variable {α : Type} [Fintype α]

lemma avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

lemma avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α ↦ a) = a := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]

lemma avg_add (f g : α → ℝ) : avg (fun i ↦ f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

def border {n : ℕ} (A : Mat n) (v : Fin n → ℤ) (x : ℤ) : Mat (n + 1) :=
  Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 1) → ℤ) (Fin.cons x v)
    (fun i ↦ Fin.cons (v i) (A i)))

lemma border_symm {n : ℕ} {A : Mat n} (h : A.IsSymm) (v : Fin n → ℤ) (x : ℤ) :
    (border A v x).IsSymm :=
  IsSymm.ext (fun i j ↦ by cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, h.apply])


/-- A fixed uniform distribution on {0,1,2,3}, encoded by two fair bits. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

def sample {n : ℕ} (x y : Fin n → Bool) : Fin n → ℤ := fun i ↦ bit (x i) + 2 * bit (y i)

def box : (n : ℕ) → (Mat n → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => box n (fun A ↦ avg fun s : Bool ↦ avg fun t : Bool ↦
      avg fun y : Fin n → Bool ↦ avg fun x : Fin n → Bool ↦
        f (border A (sample x y) (bit t + 2 * bit s)))

lemma box_mono : ∀ {n : ℕ} {f g : Mat n → ℝ}, (∀ A, f A ≤ g A) → box n f ≤ box n g
  | 0, _, _, h => h 0
  | n+1, f, g, h => by
    simp only [box]
    exact box_mono (n := n) (fun A ↦ avg_mono fun y ↦ avg_mono fun x ↦
      avg_mono fun s ↦ avg_mono fun t ↦ h _)

lemma box_const (c : ℝ) : ∀ n, box n (fun _ ↦ c) = c
  | 0 => rfl
  | n+1 => by simp only [box, avg_const, box_const c n]

lemma box_add : ∀ {n : ℕ} (f g : Mat n → ℝ),
    box n (fun A ↦ f A + g A) = box n f + box n g
  | 0, _, _ => rfl
  | n+1, f, g => by simp only [box, avg_add, box_add (n := n)]

lemma avg_mul (c : ℝ) (f : α → ℝ) : avg (fun x ↦ c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma box_mul (c : ℝ) : ∀ {n : ℕ} (f : Mat n → ℝ), box n (fun A ↦ c * f A) = c * box n f
  | 0, _ => rfl
  | n+1, f => by simp only [box, avg_mul, box_mul c (n := n)]

lemma box_symm_mono : ∀ {n : ℕ} {f g : Mat n → ℝ},
    (∀ A, A.IsSymm → f A ≤ g A) → box n f ≤ box n g
  | 0, _, _, h => h 0 isSymm_zero
  | n+1, f, g, h => by
    simp only [box]
    exact box_symm_mono (n := n) (fun A hA ↦ avg_mono fun y ↦ avg_mono fun x ↦
      avg_mono fun s ↦ avg_mono fun t ↦ h _ (border_symm hA _ _))

/-- For symmetric A the polarization of the border determinant is an adjugate inner product. -/
lemma border_formula {n : ℕ} (A : Mat n) (h : A.det ≠ 0) (v : Fin n → ℤ) (d : ℤ) :
    (border A v d).det = A.det * d - v ⬝ᵥ A.adjugate.mulVec v := by
  let B : Matrix (Fin n) Unit ℤ := .of (fun i _ ↦ v i)
  let C : Matrix Unit (Fin n) ℤ := .of (fun _ i ↦ v i)
  let D : Matrix Unit Unit ℤ := .of (fun _ _ ↦ d)
  let P : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℤ := fromBlocks A B C D
  let T : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℤ :=
    fromBlocks 1 0 (-(C * A.adjugate)) (A.det • 1)
  have hp : T * P = fromBlocks A B 0 (.of (fun (_ _ : Unit) ↦ A.det * d -
      v ⬝ᵥ A.adjugate.mulVec v)) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul,
      Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_add_cancel]
    congr 1
    ext i j
    cases i; cases j
    simp [D, B, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, sub_eq_neg_add]
  have hd := congrArg Matrix.det hp
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, one_mul, det_smul,
    Fintype.card_unit, pow_one, det_one, mul_one, det_fromBlocks_zero₂₁,
    det_unique (n := Unit), Matrix.of_apply] at hd
  have hP : P.det = (border A v d).det := by
    let e : Fin (n+1) ≃ (Fin n ⊕ Unit) := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)
    have eq : P.submatrix e e = border A v d := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [e, finSuccEquiv_zero, finSuccEquiv_succ, Equiv.optionEquivSumPUnit, P, B, C, D, border]
    exact (det_submatrix_equiv_self e P).symm.trans (congrArg Matrix.det eq)
  exact (mul_right_inj' h).mp (by simpa only [hP] using hd)

lemma polar {n : ℕ} (A : Mat n) (hm : A.IsSymm) (h : A.det ≠ 0)
    (v w : Fin n → ℤ) (d : ℤ) :
    (border A w d).det - (border A v d).det = (v - w) ⬝ᵥ A.adjugate.mulVec (v + w) := by
  have ht : A.adjugateᵀ = A.adjugate := by rw [adjugate_transpose, hm.eq]
  have he : v ⬝ᵥ A.adjugate.mulVec w = w ⬝ᵥ A.adjugate.mulVec v := by
    rw [dotProduct_mulVec, ← ht, vecMul_transpose, ht, dotProduct_comm]
  rw [border_formula A h, border_formula A h, mulVec_add, sub_dotProduct, dotProduct_add,
    dotProduct_add, he]
  ring

def indicator (P : Prop) : ℝ := if P then 1 else 0

lemma indicator_bounds (P : Prop) : 0 ≤ indicator P ∧ indicator P ≤ 1 := by
  unfold indicator
  split <;> norm_num

lemma indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · simpa [indicator, hp] using (indicator_bounds Q).1

lemma box_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → Mat n → ℝ) :
    box n (fun A ↦ ∑ i ∈ s, f i A) = ∑ i ∈ s, box n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_const]
  | insert i t hi ih => simp only [Finset.sum_insert hi, box_add, ih]

def good {n : ℕ} (K : ℕ) (A : Mat n) : ℝ := indicator (0 < A.det.natAbs ∧ A.det.natAbs ≤ K)

def small {n : ℕ} (K : ℕ) (A : Mat n) : ℝ := indicator (A.det.natAbs ≤ K)

def nonsingular {n : ℕ} (A : Mat n) : ℝ := indicator (A.det ≠ 0)

lemma good_le {n K : ℕ} (A : Mat n) : good K A ≤ nonsingular A :=
  indicator_mono (fun h e ↦ by simp [e] at h)

lemma good_le_small {n K : ℕ} (A : Mat n) : good K A ≤ small K A :=
  indicator_mono And.right

lemma avg_equiv (e : α ≃ α) (f : α → ℝ) : avg (f ∘ e) = avg f := by
  unfold avg
  rw [Fintype.sum_equiv e (f ∘ e) f (fun _ ↦ rfl)]

def flip {n : ℕ} : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ ↦ Equiv.boolNot

lemma sample_sub {n : ℕ} (sign : Bool → ℤ) (hs : ∀ b, sign b = if b then 1 else -1)
    (x y : Fin n → Bool) : sample x y - sample (flip x) y = sign ∘ x := by
  ext i
  simp only [sample, Pi.sub_apply, Function.comp_apply, hs, flip, Equiv.piCongrRight_apply]
  cases hx : x i <;> simp [bit, hx]

lemma sample_add {n : ℕ} (sign : Bool → ℤ) (hs : ∀ b, sign b = if b then 1 else -1)
    (x y : Fin n → Bool) : sample x y + sample (flip x) y = fun i ↦ 3 + 2 * sign (y i) := by
  ext i
  simp only [sample, Pi.add_apply, hs, flip, Equiv.piCongrRight_apply]
  cases hx : x i <;> cases hy : y i <;> norm_num [bit, hx, hy]

lemma pair_bound {n K : ℕ} (A : Mat n) (d : ℤ) (x y : Fin n → Bool) :
    small K (border A (sample x y) d) + small K (border A (sample (flip x) y) d) +
      indicator (2 * K < ((border A (sample (flip x) y) d).det -
        (border A (sample x y) d).det).natAbs) ≤ 2 := by
  have hb := Int.natAbs_sub_le (border A (sample (flip x) y) d).det (border A (sample x y) d).det
  unfold small indicator
  split <;> split <;> split <;> norm_num
  omega

lemma avg_sub (f g : α → ℝ) : avg (fun x ↦ f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ ↦ h x) (Nat.cast_nonneg _)

lemma one_border {n K : ℕ} (A : Mat n) (d : ℤ) (y : Fin n → Bool) :
    avg (fun x ↦ small K (border A (sample x y) d)) ≤
      1 - (1/2) * avg (fun x ↦ indicator (2 * K < ((border A (sample (flip x) y) d).det -
        (border A (sample x y) d).det).natAbs)) := by
  have h := avg_le (fun x ↦ pair_bound (K := K) A d x y)
  rw [avg_add, avg_add, show (fun x ↦ small K (border A (sample (flip x) y) d)) =
    (fun x ↦ small K (border A (sample x y) d)) ∘ flip from rfl, avg_equiv] at h
  linarith

/-- The large-determinant comparison, given the lower tail for a linear sign sum. -/
lemma border_bound
    (tail : ∀ {n : ℕ} (a : Fin n → ℤ) (J : ℕ),
      2 * (J : ℤ)^2 ≤ ∑ i, (a i)^2 → 0 < J →
      (1 : ℝ)/12 ≤ avg (fun x : Fin n → Bool ↦
        indicator (J < (∑ i, a i * Spread.sign (x i)).natAbs)))
    {n K : ℕ} (hK : 0 < K) (hn : 8 * (2 * K)^2 ≤ n) (A : Mat n) (hA : A.IsSymm) (d : ℤ) :
    avg (fun y : Fin n → Bool ↦ avg fun x : Fin n → Bool ↦
      good K (border A (sample x y) d)) ≤ 1 - (1/96) * nonsingular A := by
  by_cases h : A.det = 0
  · simp only [nonsingular, h, ne_self_iff_false, indicator, ite_false, mul_zero, sub_zero]
    exact avg_le fun y ↦ avg_le fun x ↦ (indicator_bounds _).2
  let a (y : Fin n → Bool) := A.adjugate.mulVec (fun i ↦ 3 + 2 * Spread.sign (y i))
  let P (y : Fin n → Bool) := 2 * ((2 * K : ℕ) : ℤ)^2 ≤ ∑ i, (a y i)^2
  let L (y : Fin n → Bool) := avg (fun x : Fin n → Bool ↦
    indicator (2 * K < (∑ i, a y i * Spread.sign (x i)).natAbs))
  have hdelta (x y : Fin n → Bool) : (border A (sample (flip x) y) d).det -
      (border A (sample x y) d).det = ∑ i, a y i * Spread.sign (x i) := by
    rw [polar A hA h, sample_sub Spread.sign (fun _ ↦ rfl), sample_add Spread.sign (fun _ ↦ rfl),
      dotProduct_comm]
    rfl
  have hp : (1 : ℝ)/4 ≤ avg (fun y ↦ indicator (P y)) := by
    have hspread := Spread.spread A.adjugate (by rw [det_adjugate]; exact pow_ne_zero _ h)
      (2 * K) hn (by omega)
    refine hspread.trans_eq ?_
    unfold avg
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P y <;> simp [indicator, P, a] at *
  have hl : (1 : ℝ)/48 ≤ avg L := by
    have hi : ∀ y, (1/12 : ℝ) * indicator (P y) ≤ L y := by
      intro y
      by_cases hy : P y
      · simpa [indicator, hy, L] using tail (a y) (2*K) hy (by omega)
      · have e : indicator (P y) = 0 := ite_eq_right hy
        rw [e, mul_zero]
        exact avg_nonneg (fun x ↦ (indicator_bounds _).1)
    have hb := avg_mono hi
    rw [avg_mul] at hb
    linarith
  have hb := avg_mono (fun y ↦ (avg_mono (fun x ↦ good_le_small (border A (sample x y) d))).trans
    (by simpa only [hdelta] using one_border (K := K) A d y))
  change _ ≤ avg (fun y ↦ 1 - (1/2) * L y) at hb
  rw [avg_sub, avg_const, avg_mul] at hb
  simp only [nonsingular, indicator, ite_eq_left h, mul_one]
  linarith

lemma bound_step
    (tail : ∀ {n : ℕ} (a : Fin n → ℤ) (J : ℕ),
      2 * (J : ℤ)^2 ≤ ∑ i, (a i)^2 → 0 < J →
      (1 : ℝ)/12 ≤ avg (fun x : Fin n → Bool ↦
        indicator (J < (∑ i, a i * Spread.sign (x i)).natAbs)))
    {n K : ℕ} (hK : 0 < K) (hn : 8 * (2 * K)^2 ≤ n) :
    box (n+1) (good K) ≤ 1 - (1/96) * box n nonsingular := by
  calc
    _ ≤ box n (fun A ↦ 1 + (-(1/96 : ℝ)) * nonsingular A) := by
      simp only [box]
      apply box_symm_mono
      intro A hA
      exact avg_le fun s ↦ avg_le fun t ↦ by
        simpa only [neg_mul, ← sub_eq_add_neg] using
          border_bound tail hK hn A hA (bit t + 2 * bit s)
    _ = _ := by rw [box_add, box_const, box_mul, neg_mul, sub_eq_add_neg]


/-- Isomorphism classes of finite abelian groups. No choice of representatives in the sum. -/
structure FiniteGroup where
  carrier : Type
  group : AddCommGroup carrier
  finite : Finite carrier

attribute [instance] FiniteGroup.group FiniteGroup.finite

instance : Setoid FiniteGroup where
  r G H := Nonempty (G.carrier ≃+ H.carrier)
  iseqv := ⟨fun G ↦ ⟨AddEquiv.refl G.carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

abbrev Class := Quotient (inferInstance : Setoid FiniteGroup)

def order : Class → ℕ := Quotient.lift (fun G ↦ Nat.card G.carrier)
  (fun _ _ ⟨e⟩ ↦ Nat.card_congr e.toEquiv)

def event {n : ℕ} (A : Mat n) : Class → Prop :=
  Quotient.lift (fun G ↦ Nonempty (Coker A ≃+ G.carrier)) (fun _ _ ⟨e⟩ ↦
    propext ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩)

def probability (n : ℕ) (C : Class) : ℝ := box n (fun A ↦ indicator (event A C))

lemma event_unique {n : ℕ} (A : Mat n) (C D : Class) (hC : event A C) (hD : event A D) : C = D := by
  induction C using Quotient.inductionOn with | h C =>
    induction D using Quotient.inductionOn with | h D =>
      obtain ⟨f⟩ := hC
      obtain ⟨g⟩ := hD
      exact Quotient.sound ⟨f.symm.trans g⟩

lemma det_of_event {n : ℕ} (A : Mat n) (C : Class) (hC : event A C) :
    A.det.natAbs = order C ∧ 0 < A.det.natAbs := by
  induction C using Quotient.inductionOn with | h G =>
    obtain ⟨f⟩ := hC
    have : Finite (Coker A) := Finite.of_equiv G.carrier f.symm.toEquiv
    rw [Index.index_eq A]
    exact ⟨Nat.card_congr f.toEquiv, Nat.card_pos⟩

lemma sum_prob_le (s : Finset Class) (n : ℕ) :
    ∑ C ∈ s, probability n C ≤ box n (good (max 1 (s.sup order))) := by
  have e : box n (fun A ↦ ∑ C ∈ s, indicator (event A C)) = ∑ C ∈ s, probability n C :=
    box_sum s (n := n) (fun C A ↦ indicator (event A C))
  rw [← e]
  apply box_mono
  intro A
  by_cases h : ∃ C ∈ s, event A C
  · obtain ⟨C, hCs, hC⟩ := h
    rw [sum_eq_single C]
    · have hd := det_of_event A C hC
      simp [indicator, good, hC, hd.1, hd.1 ▸ hd.2, le_max_of_le_right (Finset.le_sup hCs)]
    · intro D _ he
      simp [indicator, show ¬ event A D from fun hD ↦ he (event_unique A D C hD hC)]
    · exact fun h' ↦ (h' hCs).elim
  · rw [sum_eq_zero (fun C hC ↦ by simp [indicator, show ¬event A C from fun e ↦ h ⟨C,hC,e⟩])]
    exact (indicator_bounds _).1

lemma adjacent_bound (s : Finset Class) (n : ℕ)
    (hn : 8 * (2 * max 1 (s.sup order))^2 ≤ n) :
    min (∑ C ∈ s, probability n C) (∑ C ∈ s, probability (n+1) C) ≤ 96/97 := by
  let K := max 1 (s.sup order)
  have hK : 0 < K := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hl := (sum_prob_le s n).trans (box_mono (fun A ↦ good_le (K := K) A))
  have ht {m : ℕ} (a : Fin m → ℤ) (J : ℕ) (h : 2 * (J : ℤ)^2 ≤ ∑ i, (a i)^2)
      (hJ : 0 < J) : (1 : ℝ)/12 ≤ avg (fun x : Fin m → Bool ↦
        indicator (J < (∑ i, a i * Spread.sign (x i)).natAbs)) := by
    refine (Moment.tail a J h hJ).trans_eq ?_
    unfold avg
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [show Moment.sign = Spread.sign from rfl]
    by_cases hx : J < (∑ i, a i * Spread.sign (x i)).natAbs <;> simp [indicator, hx]
  have hu := (sum_prob_le s (n+1)).trans (bound_step @ht hK hn)
  by_contra! h
  have h₀ := h.trans_le (min_le_left _ _)
  have h₁ := h.trans_le (min_le_right _ _)
  linarith

/-- No normalized pointwise limiting distribution on finite abelian groups exists
for the full integral cokernel in this fixed, balanced symmetric ensemble. -/
theorem main : ¬ ∃ μ : Class → ℝ, (∀ C, 0 ≤ μ C) ∧ HasSum μ 1 ∧
    ∀ C, Tendsto (fun n ↦ probability n C) atTop (𝓝 (μ C)) := by
  rintro ⟨μ, _, hsum, hpoint⟩
  have hsum' : Tendsto (fun s : Finset Class ↦ ∑ C ∈ s, μ C) atTop (𝓝 1) := hsum
  obtain ⟨s, hs⟩ := ((tendsto_order.mp hsum').1 (96/97) (by norm_num)).exists
  have hlim : Tendsto (fun n ↦ ∑ C ∈ s, probability n C) atTop (𝓝 (∑ C ∈ s, μ C)) :=
    tendsto_finsetSum s (fun C _ ↦ hpoint C)
  have hev := (tendsto_order.mp hlim).1 (96/97) hs
  have heN : ∀ᶠ n : ℕ in atTop, 8 * (2 * max 1 (s.sup order))^2 ≤ n := eventually_ge_atTop _
  have heS : ∀ᶠ n : ℕ in atTop, (96/97 : ℝ) < ∑ C ∈ s, probability (n+1) C :=
    (tendsto_add_atTop_nat 1).eventually hev
  obtain ⟨n, hn, h0, h1⟩ := (heN.and (hev.and heS)).exists
  exact (not_lt_of_ge (adjacent_bound s n hn)) (lt_min h0 h1)

end
end TLMC.P00000000072
