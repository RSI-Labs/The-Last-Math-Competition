import Ram
import Disc
import Tail
import Frob

namespace TLMC.P00000000022

open Real NumberField Equiv
noncomputable section

abbrev S3 := Perm (Fin 3)
def swaps : Finset S3 := {swap 0 1, swap 0 2, swap 1 2}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma mem_swaps : ∀ g : S3, g ∈ swaps ↔ g ^ 3 ≠ 1 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma swaps_conjugacy (g : S3) : g ∈ swaps ↔ IsConj (swap 0 1) g := by
  rw [isConj_iff]
  exact (show ∀ u : S3, u ∈ swaps ↔ ∃ h : S3, h * swap 0 1 * h⁻¹ = u by decide) g

lemma swaps_card : swaps.card = 3 := by decide
lemma size : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl

variable {F : Type} [Field F] [NumberField F] (e : Gal(F/ℚ) ≃* S3)

/-- Count rational primes, not prime ideals; Frobenius is tested on the ring of integers. -/
def counted (C : Finset S3) (q : ℕ) : Prop :=
  q.Prime ∧ Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}) ∧
    ∃ σ : Gal(F/ℚ), HasFrob F q σ ∧ e σ ∈ C

open scoped Classical in
def classPrimes (C : Finset S3) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (counted e C)

def mainTerm (C : Finset S3) (x : ℝ) : ℝ := C.card * li x / (Nat.card S3 : ℝ)

def error (C : Finset S3) (x : ℝ) : ℝ := |(classPrimes e C x).card / mainTerm C x - 1|

/-- An open or closed half-band can be used; we prove separation even across conventions. -/
def tails (C : Finset S3) (band : ℝ → Prop) : Set ℝ :=
  {s | 2 < s ∧ ∀ y ≥ s, band (error e C y)}

/-- Infimum in the extended reals. No attainment assumption or default value at the empty set. -/
def scale (C : Finset S3) (band : ℝ → Prop) : EReal :=
  sInf ((fun s : ℝ ↦ (s : EReal)) '' tails e C band)

lemma scale_eq_real {C : Finset S3} {band : ℝ → Prop} (h : (tails e C band).Nonempty) :
    scale e C band = ↑(sInf (tails e C band)) := by
  have hb : BddBelow (tails e C band) := ⟨2, fun _ hx ↦ hx.1.le⟩
  have hlow : (↑(sInf (tails e C band)) : EReal) ≤ scale e C band :=
    le_sInf fun _ ⟨_, hm, he⟩ ↦ he ▸ EReal.coe_le_coe_iff.mpr (csInf_le hb hm)
  have ht (s : ℝ) (hs : s ∈ tails e C band) : scale e C band ≤ ↑s :=
    sInf_le ⟨s, hs, rfl⟩
  obtain ⟨s, hs⟩ := h
  have he := EReal.coe_toReal ((ht s hs).trans_lt (EReal.coe_lt_top s)).ne
    ((EReal.bot_lt_coe _).trans_le hlow).ne'
  refine le_antisymm ?_ hlow
  exact he ▸ EReal.coe_le_coe_iff.mpr (le_csInf ⟨s, hs⟩ fun y hy ↦
    EReal.coe_le_coe_iff.mp (he.le.trans (ht y hy)))

/-- Pointwise Chebotarev convergence suffices for finite real infima. -/
lemma tail_nonempty {C : Finset S3} {band : ℝ → Prop} (hb : ∀ r, r < 1/2 → band r)
    (hc : Filter.Tendsto (error e C) Filter.atTop (nhds 0)) : (tails e C band).Nonempty := by
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (hc.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  exact ⟨max 3 s, lt_max_of_lt_left (by norm_num), fun y hy ↦
    hb _ (hs y ((le_max_right _ _).trans hy))⟩

lemma degree_six [IsGalois ℚ F] (e : Gal(F/ℚ) ≃* S3) : Module.finrank ℚ F = 6 :=
  (IsGalois.card_aut_eq_finrank ℚ F).symm.trans ((Nat.card_congr e.toEquiv).trans size)

variable {a n q : ℕ} {x z : F}

/-- The cubic automorphisms fixing z have cube equal to the identity. -/
lemma fixed_cube (ha : 0 < a) (hx : x ^ 3 = (a : F)) (hz : IsPrimitiveRoot z 3)
    (hgen : ∀ σ : Gal(F/ℚ), σ x = x → σ z = z → σ = 1)
    (σ : Gal(F/ℚ)) (hs : σ z = z) : σ ^ 3 = 1 := by
  have h0 : (a : F) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hxx : x ≠ 0 := fun h ↦ h0 (by rw [← hx, h]; norm_num)
  have he : (σ x / x) ^ 3 = 1 := by rw [div_pow, ← map_pow, hx, map_natCast, div_self h0]
  obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one he
  have hσ : σ x = z ^ i * x := ((eq_div_iff hxx).mp hi).symm
  apply hgen
  · rw [pow_succ, sq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ, map_mul, map_pow, hs,
      hσ, map_mul, map_pow, hs, map_mul, map_pow, hs, hσ]
    have hpow : (z ^ i) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    linear_combination x * hpow
  · rw [pow_succ, sq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs, hs, hs]

lemma swap_frob (ha : 0 < a) (hx : x ^ 3 = (a : F)) (hz : IsPrimitiveRoot z 3)
    (hgen : ∀ σ : Gal(F/ℚ), σ x = x → σ z = z → σ = 1) (hq : q.Prime) (h3 : q ≠ 3)
    {σ : Gal(F/ℚ)} (hs : HasFrob F q σ) : e σ ∈ swaps ↔ q % 3 = 2 := by
  have hf := frob_z hz hq h3 hs
  have hmod : z ^ (q % 3) = z ^ q := by rw [hz.eq_orderOf, pow_mod_orderOf]
  have hnd : ¬ 3 ∣ q := fun h ↦ h3 ((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
  rw [mem_swaps, ← map_pow, ← map_one e, ne_eq, e.injective.eq_iff]
  constructor
  · intro hn
    by_contra h
    have hm : q % 3 = 1 := by omega
    exact hn (fixed_cube ha hx hz hgen σ (by rw [hf, ← hmod, hm, pow_one]))
  · intro hm he
    have hσ : σ z = z ^ 2 := by rw [hf, ← hmod, hm]
    have hz' : (σ ^ 3) z = z ^ 8 := by
      rw [pow_succ, sq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ, map_pow, hσ,
        map_pow, map_pow, hσ]; ring
    rw [he, AlgEquiv.one_apply, ← pow_mod_orderOf z 8, ← hz.eq_orderOf] at hz'
    exact (by decide : (1 : ℕ) ≠ 8 % 3) (hz.pow_inj (by decide) (by decide) (by rwa [pow_one]))

variable [IsGalois ℚ F]

lemma swaps_primes (hn : 3 ≤ n) (hx : x ^ 3 = (rad n : F)) (hz : IsPrimitiveRoot z 3)
    (hgen : ∀ σ : Gal(F/ℚ), σ x = x → σ z = z → σ = 1) (y : ℝ) :
    classPrimes e swaps y = ap y := by
  classical
  have ha := (rad_sq n).ne_zero.bot_lt
  refine Finset.filter_congr fun q _ ↦ ⟨fun ⟨hq, hu, σ, hs, hc⟩ ↦ ?_, fun ⟨hq, hm⟩ ↦ ?_⟩
  · have h3 : q ≠ 3 := by
      rintro rfl
      exact (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) (Nat.prime_iff_prime_int.mp hq)).mpr hu
        (ramified (rad_sq n) hq (rad_dvd hq hn (by decide)) hx)
    exact ⟨hq, (swap_frob e ha hx hz hgen hq h3 hs).mp hc⟩
  · obtain ⟨σ, hs⟩ := exists_frob F hq
    have hu := cubic_not_dvd_discr (degree_six e) _ _ _ hx hz hgen hq (rad_good hq hm (n := n))
    exact ⟨hq, (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) (Nat.prime_iff_prime_int.mp hq)).mp hu,
      σ, hs, (swap_frob e ha hx hz hgen hq (by omega) hs).mpr hm⟩

omit [IsGalois ℚ F] in
lemma no_unit (hx : x ^ 3 = (rad n : F)) (hz : IsPrimitiveRoot z 3)
    (hgen : ∀ σ : Gal(F/ℚ), σ x = x → σ z = z → σ = 1) :
    classPrimes e {1} n = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun q h ↦ ?_
  obtain ⟨hr, hq, hu, σ, hs, hc⟩ := Finset.mem_filter.mp h
  have hle : q ≤ n := by simpa using Finset.mem_range.mp hr
  have hm : q % 3 = 2 := by
    by_contra h
    exact (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) (Nat.prime_iff_prime_int.mp hq)).mpr hu
      (ramified (rad_sq n) hq (rad_dvd hq hle h) hx)
  have hsw := (swap_frob e (Nat.pos_of_ne_zero (rad_sq n).ne_zero) hx hz hgen hq
    (by omega) hs).mpr hm
  exact (mem_swaps _).mp hsw (by rw [Finset.mem_singleton.mp hc, one_pow])

end
end TLMC.P00000000022
