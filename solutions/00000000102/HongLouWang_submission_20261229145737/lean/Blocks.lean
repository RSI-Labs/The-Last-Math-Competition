module

public import Base
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Finset Filter
namespace TLMC.P00000000102

noncomputable section

private abbrev p := Nat.nth Nat.Prime
private theorem inc : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem many {n : ℕ} (hn : 4 ≤ n) : 2 ^ n ≤ n * Nat.primeCounting (2 ^ n) := by
  have h := Chebyshev.pi_ge_of_four_le (n := 2 ^ n)
    (le_trans hn Nat.lt_two_pow_self.le)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, div_le_iff₀
    (mul_pos (by positivity) (Real.log_pos (by norm_num)))] at h
  have e : (2 : ℝ) ^ n ≤ (n : ℝ) * Nat.primeCounting (2 ^ n) :=
    le_of_mul_le_mul_right (by linarith) (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  exact_mod_cast e

private theorem big {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

/-- A bound on the number of occurrences of any given pattern. -/
def Bound (X n m k : ℕ) : Prop := ∀ s : Finset ℕ, s.card = k → (∀ i ∈ s, i ≤ n ^ 2) →
  ((range X).filter (fun a ↦ ∀ i ∈ s, Nat.Prime (a + i))).card * n ^ k ≤ X * m

private def shortPairs (X T : ℕ) : Finset ℕ :=
  (range T).biUnion fun i ↦ (range X).filter fun a ↦
    ∀ j ∈ ({0, i+1} : Finset ℕ), Nat.Prime (a+j)

private theorem pairs_bound {X n m T : ℕ} (ht : T ≤ n ^ 2) (hs : Bound X n m 2) :
    (shortPairs X T).card * n ^ 2 ≤ T * (X * m) := by
  unfold shortPairs
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum fun i hi ↦ hs {0, i+1} (by simp) (by
    simp only [mem_insert, mem_singleton]
    have := mem_range.mp hi
    grind)).trans (by simp)

private def Gap (K T b : ℕ) : Prop :=
  ∀ i < K, p (K*b+i) + T < p (K*b+i+1)

private theorem gap_bad {K T J X : ℕ} (hx : p (K*J) ≤ X)
    (B : Finset ℕ) (hb : ∀ b ∈ B, b < J ∧ ¬ Gap K T b) :
    B.card ≤ (shortPairs X T).card := by
  classical
  have ex : ∀ b ∈ B, ∃ a ∈ shortPairs X T, p (K*b) ≤ a ∧ a < p (K*(b+1)) := by
    intro b h
    obtain ⟨bl, ng⟩ := hb b h
    unfold Gap at ng
    push Not at ng
    obtain ⟨i, il, small⟩ := ng
    have lo := inc.monotone (Nat.le_add_right (K*b) i)
    have up := inc (show K*b+i < K*(b+1) by rw [Nat.mul_succ]; omega)
    have nxt : p (K*b+i) < p (K*b+i+1) := inc (Nat.lt_succ_self _)
    have bound := inc.monotone (Nat.mul_le_mul_left K (show b+1 ≤ J from bl))
    refine ⟨_, mem_biUnion.mpr ⟨p (K*b+i+1) - p (K*b+i) - 1, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩, lo, up⟩
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Nat.prime_nth_prime _
    · rw [show p (K*b+i) + (p (K*b+i+1) - p (K*b+i) - 1 + 1) = p (K*b+i+1) by omega]
      exact Nat.prime_nth_prime _
  choose! f hf hbounds using ex
  have lt (a b) (ha : a ∈ B) (hbb : b ∈ B) (h : a < b) : f a < f b :=
    (hbounds a ha).2.trans_le ((inc.monotone (Nat.mul_le_mul_left K h)).trans (hbounds b hbb).1)
  exact card_le_card_of_injOn f hf fun a ha b hbb he ↦
    le_antisymm (le_of_not_gt fun h ↦ (lt b a hbb ha h).ne he.symm)
      (le_of_not_gt fun h ↦ (lt a b ha hbb h).ne he)

private theorem span_bound (K H J X : ℕ) (hx : p (K*J) ≤ X)
    (B : Finset ℕ) (hb : ∀ b ∈ B, b < J ∧ H < p (K*(b+1)) - p (K*b)) :
    B.card * H ≤ X := calc
  _ = ∑ _b ∈ B, H := by simp
  _ ≤ ∑ b ∈ B, (p (K*(b+1)) - p (K*b)) := sum_le_sum fun b h ↦ (hb b h).2.le
  _ ≤ ∑ b ∈ range J, (p (K*(b+1)) - p (K*b)) :=
    sum_le_sum_of_subset fun b h ↦ mem_range.mpr (hb b h).1
  _ = p (K*J) - p (K*0) := sum_range_tsub (f := fun i ↦ p (K*i))
    (fun _ _ h ↦ inc.monotone (Nat.mul_le_mul_left K h)) J
  _ ≤ X := (Nat.sub_le _ _).trans hx

private def Nice (K T H b : ℕ) : Prop :=
  Gap K T b ∧ p (K*(b+1)) - p (K*b) ≤ H

private theorem blocks {K n m T X : ℕ} (hk : 0 < K) (hn : 8*K ≤ n) (hX : X = 2 ^ n)
    (ht : 8*K*T*m ≤ n) (ht' : T ≤ n ^ 2) (hs : Bound X n m 2) :
    ∃ B : Finset ℕ, X ≤ 8*K*n*B.card ∧ ∀ b ∈ B, p (K*b) < X ∧ Nice K T (8*K*n) b := by
  classical
  have hn' : 4 ≤ n := by omega
  let J := (X.primeCounting - 1) / K
  have hπ : X ≤ n * X.primeCounting := hX.symm ▸ many hn'
  have Xbig : 8*K*n ≤ X := (Nat.mul_le_mul_right n hn).trans (hX.symm ▸ big hn')
  have Xpos : 0 < X := by rw [hX]; positivity
  have cp : 0 < X.primeCounting := Nat.pos_of_mul_pos_left (Xpos.trans_le hπ)
  have hx : p (K*J) ≤ X := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count
    (show K*J < X.primeCounting from (Nat.mul_div_le _ _).trans_lt (by omega)))
  have hj : X ≤ n * (K * (J+1)) := hπ.trans (Nat.mul_le_mul_left n
    (by have : X.primeCounting - 1 < K * (J+1) := Nat.lt_mul_div_succ _ hk; omega))
  let D := (range J).filter (Gap K T)
  let E := (range J).filter fun b ↦ ¬ Gap K T b
  let B := D.filter fun b ↦ p (K*(b+1)) - p (K*b) ≤ 8*K*n
  let F := D.filter fun b ↦ ¬ p (K*(b+1)) - p (K*b) ≤ 8*K*n
  have hE := gap_bad hx E fun b h ↦ by simpa [E] using h
  have hF := span_bound K (8*K*n) J X hx F fun b h ↦ by simp [F, D] at h; exact ⟨h.1.1, by omega⟩
  have he : 8*K*n*E.card ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    calc
      _ = 8*K*(E.card*n^2) := by ring
      _ ≤ 8*K*(T*(X*m)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hE).trans
        (pairs_bound ht' hs))
      _ = X*(8*K*T*m) := by ring
      _ ≤ X*n := Nat.mul_le_mul_left _ ht
  have d : D.card + E.card = J := (card_filter_add_card_filter_not _).trans (card_range _)
  have e : B.card + F.card = D.card := card_filter_add_card_filter_not _
  refine ⟨B, ?_, fun b h ↦ ?_⟩
  · have r : J = B.card + F.card + E.card := by omega
    rw [r] at hj
    linarith only [hj, he, hF, Xbig, Xpos]
  · simp only [B, D, mem_filter, mem_range] at h
    exact ⟨(inc (Nat.mul_lt_mul_of_pos_left h.1.1 hk)).trans_le hx, h.1.2, h.2⟩

/-- Omit the two endpoints; the left endpoint serves as origin. -/
private def vec (k b : ℕ) (i : Fin k) : ℕ :=
  p ((k+1)*b+(i.val+1)) - p ((k+1)*b)

private lemma vec_eq (k b : ℕ) (i : Fin k) :
    p ((k+1)*b) + vec k b i = p ((k+1)*b+(i.val+1)) :=
  Nat.add_sub_of_le (inc.monotone (Nat.le_add_right _ _))

private lemma vec_pos (k b : ℕ) (i : Fin k) : 0 < vec k b i :=
  Nat.sub_pos_of_lt (inc (by omega))

private lemma vec_bound (k b : ℕ) (i : Fin k) :
    vec k b i < p ((k+1)*(b+1)) - p ((k+1)*b) := by
  have h := inc (show (k+1)*b+(i.val+1) < (k+1)*(b+1) by rw [Nat.mul_succ]; omega)
  have := vec_eq k b i
  omega

private lemma vec_gap {k T b : ℕ} (h : Gap (k+1) T b) (i j : Fin k) (hij : i < j) :
    vec k b i + T < vec k b j := by
  have e := h (i.val+1) (by omega)
  have e' := inc.monotone (show (k+1)*b+(i.val+1)+1 ≤ (k+1)*b+(j.val+1) by omega)
  have := vec_eq k b i
  have := vec_eq k b j
  omega

private lemma vec_card {k T b : ℕ} (h : Gap (k+1) T b) :
    (insert 0 (univ.image (vec k b))).card = k+1 := by
  have hmono : StrictMono (vec k b) := fun i j hij ↦
    (Nat.le_add_right _ _).trans_lt (vec_gap h i j hij)
  rw [card_insert_of_notMem, card_image_of_injective _ hmono.injective, card_univ,
    Fintype.card_fin]
  exact fun he ↦ let ⟨i, _, hi⟩ := mem_image.mp he; (vec_pos k b i).ne' hi

private lemma patterns {k T n m X : ℕ} (hn : 8*(k+1) ≤ n) (hX : X = 2 ^ n)
    (ht : 8*(k+1)*T*m ≤ n) (ht' : T ≤ n ^ 2) (hs : Bound X n m 2)
    (hu : Bound X n m (k+1)) :
    ∃ V : Finset (Fin k → ℕ), n ^ k ≤ 8*(k+1)*m*V.card ∧
      ∀ v ∈ V, ∃ b, vec k b = v ∧ Nice (k+1) T (8*(k+1)*n) b := by
  classical
  obtain ⟨B, hb, hB⟩ := blocks (Nat.succ_pos k) hn hX ht ht' hs
  let V := B.image (vec k)
  have hp : 0 < X := by rw [hX]; positivity
  have pn : 0 < n := by omega
  have hcard : B.card ≤ (X*m / n^(k+1))*V.card := by
    apply card_le_mul_card_image
    intro v hv
    obtain ⟨b, h, rfl⟩ := mem_image.mp hv
    let s := insert 0 (univ.image (vec k b))
    have bd : ∀ i ∈ s, i ≤ n^2 := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact Nat.zero_le _
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (vec_bound k b j).le.trans ((hB b h).2.2.trans
        (by rw [sq]; exact Nat.mul_le_mul_right _ hn))
    have hh := hu s (vec_card (hB b h).2.1) bd
    refine le_trans (card_le_card_of_injOn (fun c ↦ p ((k+1)*c)) ?_ ?_)
      ((Nat.le_div_iff_mul_le (pow_pos pn _)).mpr hh)
    · intro c hc
      obtain ⟨hc, eq⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_range.mpr (hB c hc).1, fun i hi ↦ ?_⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact Nat.prime_nth_prime _
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      rw [← eq, vec_eq]
      exact Nat.prime_nth_prime _
    · exact fun c _ d _ eq ↦ Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (inc.injective eq)
  refine ⟨V, ?_, fun v hv ↦ ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp pn)
    calc
      _ = X*n^(k+1) := by ring
      _ ≤ (8*(k+1)*n*((X*m / n^(k+1))*V.card))*n^(k+1) :=
        Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_left _ hcard))
      _ = 8*(k+1)*n*V.card*(X*m / n^(k+1)*n^(k+1)) := by ring
      _ ≤ 8*(k+1)*n*V.card*(X*m) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  · obtain ⟨b, h, eq⟩ := mem_image.mp hv
    exact ⟨b, eq, (hB b h).2⟩

private lemma collision {k U D : ℕ} (V : Finset (Fin k → ℕ)) (w : Fin k → ℕ)
    (hv : ∀ v ∈ V, ∀ i, v i + D * w i < U) (hc : U ^ k < V.card * D) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ i, b i = a i + d * w i := by
  classical
  let G := V ×ˢ range D
  let F (z : ↥G) (i : Fin k) : Fin U :=
    ⟨z.val.1 i + z.val.2 * w i, by
      obtain ⟨ha, hr⟩ := mem_product.mp z.property
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp hr).le) _)
        (hv _ ha i)⟩
  have low : (univ : Finset (Fin k → Fin U)).card < (univ : Finset ↥G).card := by
    simpa [G, Fintype.card_fun] using hc
  obtain ⟨x, _, y, _, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to low
    (f := F) (fun _ _ ↦ mem_univ _)
  have step (u v : ↥G) (he : F u = F v) (lt : v.val.2 < u.val.2) :
      ∃ a ∈ V, ∃ b ∈ V, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ i, b i = a i + d * w i := by
    obtain ⟨ha, hr⟩ := mem_product.mp u.property
    refine ⟨_, ha, _, (mem_product.mp v.property).1, u.val.2 - v.val.2,
      Nat.sub_pos_of_lt lt, (Nat.sub_le _ _).trans (mem_range.mp hr).le, fun i ↦ ?_⟩
    have heq : u.val.1 i + u.val.2 * w i = v.val.1 i + v.val.2 * w i :=
      congrArg Fin.val (congrFun he i)
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (w i) lt.le
    omega
  rcases lt_trichotomy x.val.2 y.val.2 with hl | he | hg
  · exact step y x eq.symm hl
  · apply False.elim (ne (Subtype.ext (Prod.ext _ he)))
    funext i
    have heq : x.val.1 i + x.val.2 * w i = y.val.1 i + y.val.2 * w i :=
      congrArg Fin.val (congrFun eq i)
    rw [he] at heq
    exact Nat.add_right_cancel heq
  · exact step x y eq hg

private lemma inside {k a y : ℕ} (hh : y+1 < p ((k+1)*(a+1)) - p ((k+1)*a))
    (hp : Nat.Prime (p ((k+1)*a) + 1 + y)) : ∃ i : Fin k, vec k a i = y+1 := by
  let l := (k+1)*a
  let r := Nat.count Nat.Prime (p l + 1 + y)
  have e : p r = p l + 1 + y := Nat.nth_count hp
  have hr : l < r := inc.lt_iff_lt.mp (by omega)
  rw [Nat.mul_succ] at hh
  have hrl : r < l + (k+1) := inc.lt_iff_lt.mp (by dsimp [l] at *; omega)
  let i : Fin k := ⟨r - l - 1, by omega⟩
  have h : (k+1)*a + (i.val+1) = r := show l + (r-l-1+1) = r by omega
  have h' := vec_eq k a i
  rw [h, e] at h'
  refine ⟨i, ?_⟩
  exact Nat.add_left_cancel (h'.trans ((Nat.add_assoc (p l) 1 y).trans
    (congrArg (p l + ·) (Nat.add_comm 1 y))))

private lemma readout {k T a b : ℕ} (hk : 0 < k) (ha : Gap (k+1) T a)
    (hb : Gap (k+1) T b) (w : Fin k → ℕ) (hw : ∀ i, w i ≤ T)
    (he : ∀ i, vec k b i = vec k a i + w i) :
    ∃ A B H : ℕ, ∀ x, Mark A B H T x ↔ ∃ i, x = w i := by
  let M := univ.sup (vec k b)
  have top (i) : vec k b i ≤ M := le_sup (mem_univ _)
  have mp : 0 < M := (vec_pos k b ⟨0, hk⟩).trans_le (top _)
  have ma : M < p ((k+1)*(a+1)) - p ((k+1)*a) := by
    apply (Finset.sup_lt_iff (by have := inc (show (k+1)*a < (k+1)*(a+1) by
      rw [Nat.mul_succ]; omega); exact Nat.sub_pos_of_lt this)).mpr
    intro i _
    have hgap := ha (i.val+1) (by omega)
    have lim := inc.monotone (show (k+1)*a+(i.val+1)+1 ≤ (k+1)*(a+1) by
      rw [Nat.mul_succ]; omega)
    have := vec_eq k a i
    specialize he i
    specialize hw i
    omega
  have mb : M < p ((k+1)*(b+1)) - p ((k+1)*b) := by
    have h := inc (show (k+1)*b < (k+1)*(b+1) by rw [Nat.mul_succ]; omega)
    exact (Finset.sup_lt_iff (Nat.sub_pos_of_lt h)).mpr fun i _ ↦ vec_bound k b i
  refine ⟨p ((k+1)*a)+1, p ((k+1)*b)+1, M-1, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hx, y, hy, pa, pb, hxy⟩
    obtain ⟨i, hi⟩ := inside (k := k) (a := a) (y := y) (by omega) pa
    obtain ⟨j, hj⟩ := inside (k := k) (a := b) (y := y+x) (by omega) pb
    have := he j
    rcases lt_trichotomy i j with h | rfl | h
    · have := vec_gap ha i j h
      omega
    · exact ⟨i, by omega⟩
    · have := vec_gap hb j i h
      have := he i
      have := hw i
      omega
  · rintro ⟨i, rfl⟩
    have := vec_pos k a i
    have := top i
    have := he i
    refine ⟨hw i, vec k a i - 1, by omega, ?_, ?_, by omega⟩
    · rw [show p ((k+1)*a) + 1 + (vec k a i - 1) = p ((k+1)*a) + vec k a i by omega,
        vec_eq]
      exact Nat.prime_nth_prime _
    · rw [show p ((k+1)*b) + 1 + (vec k a i - 1 + w i) = p ((k+1)*b) + vec k b i by omega,
        vec_eq]
      exact Nat.prime_nth_prime _

/-- A fourth-root loss in the upper bound for prime tuples suffices. -/
theorem code_of_bound
    (sieveBound : ∀ l, ∀ᶠ m : ℕ in atTop, Bound (2 ^ (m ^ 4)) (m ^ 4) m l)
    (s : Finset ℕ) : ∃ d a b h t : ℕ, 0 < d ∧ ∀ x : ℕ, Mark a b h t x ↔ ∃ i ∈ s, x = d*i := by
  classical
  by_cases empty : s = ∅
  · exact ⟨1, 0, 0, 0, 0, by decide, by simp [Mark, empty, Nat.not_prime_zero]⟩
  let k := s.card
  have hk : 0 < k := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
  let w (i : Fin k) := (s.equivFin.symm i).val
  let W := s.sup id
  have hw (i) : w i ≤ W := le_sup (f := id) (s.equivFin.symm i).property
  let C := 8 * (k+1)
  have cp : 0 < C := by unfold C; omega
  obtain ⟨m, h2, hu, hm, hm', hm''⟩ := ((sieveBound 2).and ((sieveBound (k+1)).and
    ((eventually_ge_atTop (C*W)).and ((eventually_ge_atTop C).and
      (eventually_gt_atTop ((C+1)^k*C)))))).exists
  have mp : 0 < m := cp.trans_le hm'
  let n := m^4
  let D := m^2
  let T := D*W
  have mn : m ≤ n := Nat.le_self_pow (by decide) _
  have tn : T ≤ n := calc
    _ ≤ m^2*m := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left W cp).trans hm)
    _ = m^3 := by ring
    _ ≤ n := Nat.pow_le_pow_right mp (by decide)
  have ht : C*T*m ≤ n := calc
    _ = m^3*(C*W) := by dsimp [T,D]; ring
    _ ≤ m^3*m := Nat.mul_le_mul_left _ hm
    _ = n := by dsimp [n]; ring
  obtain ⟨V, size, good⟩ := patterns (k := k) (hm'.trans mn) rfl ht
    (tn.trans (Nat.le_self_pow (by decide) _)) h2 hu
  have hv (v) (h : v ∈ V) (i) : v i + D*w i < (C+1)*n := by
    obtain ⟨b, rfl, _, bd⟩ := good v h
    have h₁ : vec k b i < C*n := (vec_bound k b i).trans_le bd
    have h₂ := (Nat.mul_le_mul_left D (hw i)).trans tn
    rw [Nat.succ_mul]; omega
  have hc : ((C+1)*n)^k < V.card * D := by
    have vp : 0 < V.card := Nat.pos_of_mul_pos_left ((pow_pos (mp.trans_le mn) k).trans_le size)
    calc
      _ = (C+1)^k*n^k := mul_pow _ _ _
      _ ≤ (C+1)^k*(C*m*V.card) := Nat.mul_le_mul_left _ size
      _ = V.card*m*((C+1)^k*C) := by ring
      _ < V.card*m*m := Nat.mul_lt_mul_of_pos_left hm'' (Nat.mul_pos vp mp)
      _ = V.card*D := by dsimp [D]; ring
  obtain ⟨u, h₁, v, h₂, d, dp, dl, e⟩ := collision V w hv hc
  obtain ⟨a, rfl, ga, _⟩ := good u h₁
  obtain ⟨b, rfl, gb, _⟩ := good v h₂
  obtain ⟨A,B,H,h⟩ := readout hk ga gb (fun i ↦ d*w i)
    (fun i ↦ Nat.mul_le_mul dl (hw i)) e
  refine ⟨d,A,B,H,T,dp,fun x ↦ (h x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (s.equivFin.symm i).property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨s.equivFin ⟨i, hi⟩, by simp [w]⟩

end
end TLMC.P00000000102
