import Mathlib

namespace TLMC.P00000000097

private lemma powerFactor {a b c n : ℕ} (h : a.Coprime b) (e : a*b = c^n) :
    ∃ d, a = d^n := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) e

private lemma splitFive {u v d : ℕ} (hc : u.Coprime v) (e : u*v = 5*d^4) :
    ∃ r s : ℕ, d = r*s ∧ u+v = r^4 + 5*s^4 := by
  have aux : ∀ a b : ℕ, a.Coprime b → a*b = 5*d^4 → 5 ∣ b →
      ∃ r s : ℕ, d = r*s ∧ a+b = r^4 + 5*s^4 := by
    rintro a b h he ⟨w, rfl⟩
    have hw : a.Coprime w := h.of_dvd_right (Nat.dvd_mul_left _ _)
    have E : a*w = d^4 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by linarith)
    obtain ⟨r, hr⟩ := powerFactor hw E
    obtain ⟨s, hs⟩ := powerFactor hw.symm ((mul_comm w a).trans E)
    exact ⟨r, s, Nat.pow_left_injective (by decide : 4 ≠ 0)
      (by change d^4 = (r*s)^4; rw [mul_pow, ← hr, ← hs, E]), by rw [hr, hs]⟩
  rcases Nat.prime_five.dvd_mul.mp (show 5 ∣ u*v by rw [e]; exact dvd_mul_right _ _) with h|h
  · rw [add_comm u v]
    exact aux v u hc.symm ((mul_comm _ _).trans e) h
  · exact aux u v hc e h

private lemma copFive {u v d : ℕ} (h : d.Coprime (u+v)) (e : u*v = 5*d^4) :
    u.Coprime v := by
  refine Nat.coprime_of_dvd fun p hp hu hv ↦ ?_
  have hpd : p.Coprime d := (h.symm.of_dvd_left (dvd_add hu hv))
  have hd : p^2 ∣ 5*d^4 := e ▸ (show p^2 ∣ u*v by rw [sq]; exact mul_dvd_mul hu hv)
  have hf := ((hpd.pow_left 2).pow_right 4).dvd_of_dvd_mul_right hd
  rcases (Nat.dvd_prime Nat.prime_five).mp hf with h1|h5
  · nlinarith [hp.two_le]
  · have : p ≤ 2 ∨ 3 ≤ p := by omega
    rcases this with hl|hl <;> nlinarith

private lemma modFour (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a % 4 <;> decide

private lemma oddSq {a : ℕ} (h : ¬ 2 ∣ a) : a^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have : a % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases he : a % 8 <;> first | decide | omega

-- Normalization of the two factors of 5 b⁴.
private lemma normalize {a b c : ℕ} (hb : 0 < b) (hab : b < a) (hc : a.Coprime b)
    (e : c^2 + 3*a^2*b^2 = a^4 + b^4) :
    ∃ r s : ℕ, b = 2*(r*s) ∧ r.Coprime s ∧ a^2 = (r^2+s^2)*(r^2+5*s^2) := by
  have ha : 0 < a := by omega
  have hab2 : b^2 < a^2 := by gcongr
  have h3 : 3*b^2 ≤ 2*a^2 := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_right (a^2) hn.le, Nat.mul_le_mul_right (b^2) hab2.le,
      Nat.mul_lt_mul_of_pos_right hab2 (by positivity : 0 < a^2)]
  have h4 : 3*b^2 + 2*c ≤ 2*a^2 := by
    by_contra! hn
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h3
    have : t < 2*c := by omega
    nlinarith [show t^2 < (2*c)^2 by gcongr, congrArg (fun z : ℕ ↦ z^2) ht,
      congrArg (fun z : ℕ ↦ z*b^2) ht]
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h4
  let m := l + 4*c
  have prod : l*m = 5*b^4 := by
    dsimp [m]
    nlinarith [congrArg (fun z : ℕ ↦ z^2) hl, congrArg (fun z : ℕ ↦ z*b^2) hl]
  have sum : l+m+6*b^2 = 4*a^2 := by dsimp [m]; omega
  by_cases hb2 : 2 ∣ b
  · obtain ⟨d, hd⟩ := hb2
    have hao : ¬ 2 ∣ a := fun h ↦ Nat.prime_two.ne_one
      ((hc.of_dvd_left h).eq_one_of_dvd ⟨d,hd⟩)
    have hco : ¬ 2 ∣ c := by
      intro h
      have hh : 2 ∣ a^4 := by
        apply (Nat.dvd_add_iff_left (show 2 ∣ b^4 by rw [hd, mul_pow]; exact ⟨8*d^4, by ring⟩)).mpr
        rw [← e]
        exact dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_right
          (dvd_pow (show 2 ∣ b from ⟨d, hd⟩) (by decide)) _)
      exact hao (Nat.prime_two.dvd_of_dvd_pow hh)
    have hoa : a % 2 = 1 := by omega
    have hoc : c % 2 = 1 := by omega
    have hcd := oddSq hco
    have had := oddSq hao
    have hl4 : 4 ∣ l := by rw [hd, mul_pow] at hl; omega
    obtain ⟨u, hu⟩ := hl4
    have hm : m = 4*(u+c) := by dsimp [m]; omega
    rw [hu, hm, hd] at prod sum
    have eu : u*(u+c) = 5*d^4 := by linarith
    have su : u+(u+c) + 6*d^2 = a^2 := by linarith
    have hdu : d.Coprime (u+(u+c)) := by
      rw [← Nat.coprime_add_iff_left (show d ∣ 6*d^2 by exact ⟨6*d, by ring⟩), su]
      exact (hc.symm.of_dvd_left (show d ∣ b by rw [hd]; exact Nat.dvd_mul_left _ _)).pow_right 2
    have cop := copFive hdu eu
    obtain ⟨r,s,hrs,he⟩ := splitFive cop eu
    refine ⟨r,s,by rw [hd, hrs], ?_, by rw [he, hrs] at su; nlinarith⟩
    rw [hrs, he] at hdu
    have hr := (Nat.coprime_mul_iff_left.mp hdu).2
    rw [Nat.coprime_add_iff_left (show s ∣ 5*s^4 from ⟨5*s^3, by ring⟩),
      Nat.coprime_pow_right_iff (by decide)] at hr
    exact hr.symm
  · have hbl : b.Coprime (l+m) := by
      rw [← Nat.coprime_add_iff_left (show b ∣ 6*b^2 from ⟨6*b, by ring⟩), sum]
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hb2).symm.pow_right 2).mul_right
        (hc.symm.pow_right 2)
    obtain ⟨r,s,hrs,he⟩ := splitFive (copFive hbl prod) prod
    have hr := oddSq (show ¬ 2 ∣ r from fun h ↦ hb2 (hrs ▸ dvd_mul_of_dvd_left h s))
    have hs := oddSq (show ¬ 2 ∣ s from fun h ↦ hb2 (hrs ▸ dvd_mul_of_dvd_right h r))
    have E : (r^2+s^2)*(r^2+5*s^2) = 4*a^2 := by rw [he,hrs] at sum; nlinarith
    obtain ⟨i,hi⟩ : ∃ i, r^2 = 8*i+1 := ⟨r^2/8, by omega⟩
    obtain ⟨j,hj⟩ : ∃ j, s^2 = 8*j+1 := ⟨s^2/8, by omega⟩
    rw [hi,hj] at E
    ring_nf at E
    have := modFour a
    omega

set_option maxHeartbeats 800000 in
private lemma descend {a b r s : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (eb : b = 2*(r*s)) (hrs : r.Coprime s)
    (ea : a^2 = (r^2+s^2)*(r^2+5*s^2)) :
    ∃ u v : ℕ, 0 < v ∧ v < b ∧ v < u ∧ u.Coprime v ∧
      r^2 + 3*u^2*v^2 = u^4+v^4 := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at eb; omega)
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at eb; omega)
  have ha : a.Coprime 2 := hc.of_dvd_right ⟨_, eb⟩
  have ht : (r^2+s^2).Coprime 2 := (ha.pow_left 2).of_dvd_left ⟨_,ea⟩
  have hts : (r^2+s^2).Coprime s := by
    rw [Nat.coprime_comm, Nat.coprime_add_iff_left (show s ∣ s^2 from dvd_pow_self s (by decide))]
    exact hrs.symm.pow_right 2
  have htw : (r^2+s^2).Coprime (r^2+5*s^2) := by
    rw [show r^2+5*s^2 = (r^2+s^2)+4*s^2 by ring, Nat.coprime_self_add_right]
    exact (ht.pow_right 2).mul_right (hts.pow_right 2)
  obtain ⟨t,et⟩ := powerFactor htw ea.symm
  obtain ⟨w,ew⟩ := powerFactor htw.symm ((mul_comm _ _).trans ea.symm)
  have hto : ¬ 2 ∣ t := Nat.prime_two.coprime_iff_not_dvd.mp
    ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp (et ▸ ht.symm))
  have hwo : ¬ 2 ∣ w := by
    have h := (ha.pow_left 2).symm.of_dvd_right
      (show w^2 ∣ a^2 by rw [ea,ew]; exact dvd_mul_left _ _)
    exact Nat.prime_two.coprime_iff_not_dvd.mp ((Nat.coprime_pow_right_iff (by decide) _ _).mp h)
  have hlt : t < w := by nlinarith [show 0 < s^2 by positivity]
  obtain ⟨B,hB⟩ : ∃ B, w = t + 2*B := ⟨(w-t)/2, by omega⟩
  have hprod : (t+B)*B = s^2 := by rw [hB] at ew; nlinarith
  have hts' : t.Coprime (s^2) := by
    rw [et, Nat.coprime_pow_left_iff (by decide)] at hts
    exact hts.pow_right 2
  rw [← hprod] at hts'
  have hAB := Nat.coprime_add_self_left.mpr (Nat.coprime_mul_iff_right.mp hts').2
  obtain ⟨u,hu⟩ := powerFactor hAB hprod
  obtain ⟨v,hv⟩ := powerFactor hAB.symm ((mul_comm _ _).trans hprod)
  have htpos : 0 < t := by nlinarith
  have hvpos : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    simp [this] at hv
    omega
  have huv : v < u := by nlinarith
  have hvs : v ≤ s := by
    have : B ≤ (t+B)*B := Nat.le_mul_of_pos_left B (by omega)
    rw [hprod, hv] at this
    exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp this
  have hsb : s < b := by nlinarith [Nat.le_mul_of_pos_left s hr]
  have hcop : u.Coprime v := by
    rw [hu,hv,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at hAB
    exact hAB
  refine ⟨u,v,hvpos,lt_of_le_of_lt hvs hsb,huv,hcop,?_⟩
  have he : u^2 = t+v^2 := by omega
  rw [hu,hv] at hprod
  nlinarith [congrArg (fun z : ℕ ↦ z^2) he, congrArg (fun z : ℕ ↦ z*v^2) he]

private theorem noQuartic (b : ℕ) : ∀ a c : ℕ, 0 < b → b < a → a.Coprime b →
    c^2 + 3*a^2*b^2 = a^4 + b^4 → False := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a c hb hab hc e
    obtain ⟨r,s,eb,hrs,ea⟩ := normalize hb hab hc e
    obtain ⟨u,v,hv,hvb,hu,huv,e'⟩ := descend hb hc eb hrs ea
    exact ih v hvb u r hv hu huv e'

private lemma clearSquares {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    {y : ℚ} (e : y^2 = (m / (n : ℚ))^3 - 3*(m / (n : ℚ))^2 + m / (n : ℚ)) : False := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have he : (y*n^2)^2 = (m : ℚ)*n*((m : ℚ)^2+n^2-3*m*n) := by
    rw [mul_pow,e]; field_simp; ring
  have hle : 3*m*n ≤ m^2+n^2 := by
    have h : (0 : ℚ) ≤ (m : ℚ)^2+n^2-3*m*n :=
      nonneg_of_mul_nonneg_right (he ▸ sq_nonneg (y*n^2)) (by positivity : (0 : ℚ) < m*n)
    exact_mod_cast (sub_nonneg.mp h)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  have hk' : (m : ℚ)^2+n^2 = 3*m*n+k := by exact_mod_cast hk
  have hs : IsSquare (m*n*k) := by
    apply Rat.isSquare_natCast_iff.mp
    rw [isSquare_iff_exists_sq]
    exact ⟨y*n^2, by push_cast; rw [he,hk']; ring⟩
  obtain ⟨z,hz⟩ := IsSquare.exists_sq _ hs
  have hm' : m.Coprime k := by
    rw [← Nat.coprime_add_iff_right (show m ∣ 3*m*n from ⟨3*n,by ring⟩), ← hk,
      Nat.coprime_add_iff_right (dvd_pow_self _ (by decide))]
    exact hc.pow_right 2
  have hn'' : n.Coprime k := by
    rw [← Nat.coprime_add_iff_right (show n ∣ 3*m*n from dvd_mul_left _ _), ← hk,
      Nat.coprime_add_iff_left (dvd_pow_self _ (by decide))]
    exact hc.symm.pow_right 2
  obtain ⟨a,ha⟩ := powerFactor (hc.mul_right hm') (show m*(n*k) = z^2 by rwa [← mul_assoc])
  obtain ⟨b,hb⟩ := powerFactor (hc.symm.mul_right hn'') (show n*(m*k) = z^2 by
    rw [← mul_assoc,mul_comm n m,hz])
  obtain ⟨c,hc'⟩ := powerFactor (hm'.mul_left hn'').symm ((mul_comm _ _).trans hz)
  rw [ha,hb,hc'] at hk
  rw [ha,hb,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at hc
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at ha; omega)
  have hbp : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
  rcases lt_trichotomy a b with h|h|h
  · exact noQuartic a b c hap h hc.symm (by linarith)
  · subst a; nlinarith [show 0 < b^4 by positivity]
  · exact noQuartic b a c hbp h hc (by linarith)

theorem rationalPoint {x y : ℚ} (h : y^2 = x^3 - 3*x^2 + x) : x = 0 ∧ y = 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx.le (sq_nonneg x)]
  · subst x; exact ⟨rfl, by nlinarith⟩
  · have hnum := Rat.num_pos.mpr hx
    have hx' : (x.num.natAbs : ℚ) / x.den = x := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le, Rat.num_div_den]
    exact (clearSquares (by omega : 0 < x.num.natAbs) x.den_pos x.reduced
      (y := y) (by rw [hx']; exact h)).elim

open WeierstrassCurve WeierstrassCurve.Affine

/-- An integral Weierstrass model, used over both the rationals and residue fields. -/
def model : WeierstrassCurve ℤ := ⟨0, -3, 0, 1, 0⟩

abbrev realize (W : WeierstrassCurve ℤ) (K : Type) [CommRing K] : WeierstrassCurve K :=
  W.map (Int.castRingHom K)

lemma disc (K : Type) [Field K] : (realize model K).Δ = 80 := by
  unfold realize
  rw [map_Δ]
  have : model.Δ = 80 := by decide
  rw [this]; norm_num

lemma eqModel {K : Type} [Field K] {x y : K} :
    (realize model K).toAffine.Equation x y ↔ y^2 = x^3 - 3*x^2 + x := by
  rw [equation_iff]
  simp [realize, model, WeierstrassCurve.map, sub_eq_add_neg]

instance goodQ : (realize model ℚ).IsElliptic := by
  constructor
  rw [disc, isUnit_iff_ne_zero]; norm_num

lemma rank_zero : Module.rank ℤ (realize model ℚ).toAffine.Point = 0 := by
  apply Module.rank_eq_zero_iff_isTorsion.mpr
  intro P
  refine ⟨⟨(2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
  change (2 : ℤ) • P = 0
  rw [two_zsmul]
  cases P with
  | zero => exact zero_add _
  | some x y h =>
    obtain ⟨rfl,rfl⟩ := rationalPoint (eqModel.mp h.left)
    apply Point.add_self_of_Y_eq
    simp [negY, realize, model, WeierstrassCurve.map]

/-- Rational singular moduli, indexed here by increasing absolute discriminant. -/
def cmValues : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
   -884736000, -147197952000, -262537412640768000}

lemma j_model : (realize model ℚ).j = 55296/5 := by
  rw [j_eq,disc]
  have h : (realize model ℚ).c₄ = 96 := by
    unfold realize
    rw [map_c₄, show model.c₄ = 96 by decide]; norm_num
  rw [h]; norm_num

lemma nonCM : (realize model ℚ).j ∉ cmValues := by
  rw [j_model]; norm_num [cmValues]

private lemma extra {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : (80 : K) ≠ 0) :
    ∃ x y : K, x ≠ 0 ∧ y^2 = x^3 - 3*x^2 + x := by
  by_cases ha : IsSquare (-1 : K)
  · obtain ⟨y,hy⟩ := IsSquare.exists_sq _ ha
    exact ⟨1,y,one_ne_zero,by rw [← hy]; ring⟩
  by_cases hb : IsSquare (-5 : K)
  · obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hb
    exact ⟨-1,y,neg_ne_zero.mpr one_ne_zero,by rw [← hy]; ring⟩
  have h4 : (4 : K) ≠ 0 := fun e ↦ h (by linear_combination 20*e)
  have h5 : (5 : K) ≠ 0 := fun e ↦ h (by linear_combination 16*e)
  have hs : IsSquare (5 : K) := by
    apply (quadraticChar_one_iff_isSquare h5).mp
    rw [show (5 : K) = (-1)*(-5) by ring, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hb]
    norm_num
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hs
  exact ⟨4,2*y,h4,by linear_combination -4*hy⟩

private lemma threePoints {G : Type} [Finite G] (a b c : G) (h : a ≠ b) (k : a ≠ c)
    (l : b ≠ c) : 2 < Nat.card G := by
  have hi : Function.Injective ![a,b,c] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,k,l,Ne.symm h,Ne.symm k,Ne.symm l]
  change 3 ≤ Nat.card G
  simpa using Nat.card_le_card_of_injective _ hi

theorem composite {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : (realize model K).Δ ≠ 0) : ¬Nat.Prime (Nat.card (realize model K).toAffine.Point) := by
  let W := (realize model K).toAffine
  have hf : Finite W.Point := by
    have : Finite (WithZero {xy : K × K // W.Nonsingular xy.1 xy.2}) := by
      change Finite (Option {xy : K × K // W.Nonsingular xy.1 xy.2})
      infer_instance
    exact Finite.of_injective _ W.nonsingularPointEquiv.injective
  have h0 : W.Nonsingular 0 0 :=
    (equation_iff_nonsingular_of_Δ_ne_zero h).mp (eqModel.mpr (by ring))
  obtain ⟨x,y,hx,he⟩ := extra (K := K) ((disc K) ▸ h)
  have h1 : W.Nonsingular x y :=
    (equation_iff_nonsingular_of_Δ_ne_zero h).mp (eqModel.mpr he)
  have ho : addOrderOf (Point.some 0 0 h0) = 2 := by
    apply addOrderOf_eq_prime _ (Point.some_ne_zero h0)
    rw [two_smul]
    exact Point.add_self_of_Y_eq (by simp [negY,W,model,WeierstrassCurve.map])
  apply Nat.not_prime_of_dvd_of_lt (ho ▸ addOrderOf_dvd_natCard (Point.some 0 0 h0) :
    2 ∣ Nat.card W.Point) le_rfl
  exact threePoints (Point.some x y h1) (Point.some 0 0 h0) 0
    (fun eq ↦ hx (Point.some.inj eq).1) (Point.some_ne_zero h1) (Point.some_ne_zero h0)

/-- Good primes of the model with prime point count, including the point at infinity. -/
def primeOrders (W : WeierstrassCurve ℤ) : Set ℕ :=
  {p | p.Prime ∧ (realize W (ZMod p)).Δ ≠ 0 ∧
    Nat.Prime (Nat.card (realize W (ZMod p)).toAffine.Point)}

lemma noPrimes : primeOrders model = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨hp,hd,hn⟩
  have : Fact p.Prime := ⟨hp⟩
  exact composite (K := ZMod p) hd hn

open Filter Asymptotics

noncomputable def count (S : Set ℕ) (x : ℝ) : ℝ :=
  (S ∩ {p : ℕ | (p : ℝ) ≤ x}).ncard

/-- The proposed assertion, allowing any choice of the asymptotic constant. -/
def Conjecture : Prop :=
  ∀ (W : WeierstrassCurve ℤ) [_h : (realize W ℚ).IsElliptic],
    (realize W ℚ).j ∉ cmValues → Module.rank ℤ (realize W ℚ).toAffine.Point = 0 →
    (primeOrders W).Infinite ∧ ∃ C : ℝ,
      count (primeOrders W) ~[atTop] (fun x ↦ C * Real.sqrt x / Real.log x ^ 2)

theorem main : ¬ Conjecture := by
  intro h
  have hi := (h model nonCM rank_zero).1
  rw [noPrimes] at hi
  exact hi Set.finite_empty

end TLMC.P00000000097
