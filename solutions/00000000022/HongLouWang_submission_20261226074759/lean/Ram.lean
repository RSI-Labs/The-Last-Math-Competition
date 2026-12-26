import Mathlib

namespace TLMC.P00000000022
open NumberField Ideal

/-- If q divides the squarefree radicand, the image of (q) lies in P². -/
theorem ramified {F : Type} [Field F] [NumberField F] {a q : ℕ} (ha : Squarefree a)
    (hq : q.Prime) (hd : q ∣ a) {x : F} (hx : x ^ 3 = (a : F)) : (q : ℤ) ∣ discr F := by
  have hqi := Nat.prime_iff_prime_int.mp hq
  let I : Ideal ℤ := span {(q : ℤ)}
  have hi : I.IsPrime := (span_singleton_prime hqi.ne_zero).mpr hqi
  have hi0 : I ≠ ⊥ := mt span_singleton_eq_bot.mp hqi.ne_zero
  obtain ⟨P, _, hp, hov⟩ := I.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal (𝓞 F))
    (by rw [under_bot]; exact bot_le)
  have hover : P.LiesOver I := (liesOver_iff ..).mpr hov.symm
  have hle : map (algebraMap ℤ (𝓞 F)) I ≤ P := map_le_iff_le_comap.mpr hov.ge
  have hqP : (q : 𝓞 F) ∈ P := by
    simpa using (mem_of_liesOver P I q).mp (mem_span_singleton.mpr dvd_rfl)
  have hint : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 3)
    (hx.symm ▸ isIntegral_natCast a)
  let y : 𝓞 F := ⟨x, hint⟩
  have hy : y ^ 3 = (a : 𝓞 F) := RingOfIntegers.ext (by
    change algebraMap (𝓞 F) F (y ^ 3) = algebraMap (𝓞 F) F a
    rw [map_pow, map_natCast]; exact hx)
  obtain ⟨b, hb⟩ := hd
  have hcop : q.Coprime b := hq.coprime_iff_not_dvd.mpr fun hd' ↦
    Nat.squarefree_iff_prime_squarefree.mp ha q hq (hb.symm ▸ mul_dvd_mul_left q hd')
  obtain ⟨u, v, huv⟩ := hcop.isCoprime.map (algebraMap ℤ (𝓞 F))
  simp only [map_natCast] at huv
  have he : y ^ 3 = (q : 𝓞 F) * b := by rw [hy, hb, Nat.cast_mul]
  have hyP : y ∈ P := hp.mem_of_pow_mem 3 (by rw [he]; exact P.mul_mem_right _ hqP)
  have hqb : (q : 𝓞 F) * b ∈ P ^ 2 := he ▸
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (Ideal.pow_mem_pow hyP 3))
  have hq2 : (q : 𝓞 F) ∈ P ^ 2 := by
    have hqq : (q : 𝓞 F) ^ 2 ∈ P ^ 2 := pow_mem_pow hqP 2
    have heq : (q : 𝓞 F) = u * q ^ 2 + v * (q * b : 𝓞 F) := by
      linear_combination (q : 𝓞 F) * huv.symm
    exact heq.symm ▸ (P ^ 2).add_mem ((P ^ 2).mul_mem_left u hqq) ((P ^ 2).mul_mem_left v hqb)
  have hne : I.ramificationIdx' P ≠ 1 := (ramificationIdx'_ne_one_iff hle).mpr (by
    simpa only [I, Ideal.map_span, Set.image_singleton, map_natCast,
      span_singleton_le_iff_mem] using hq2)
  by_contra hn
  have hun := (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hqi).mp hn
  exact hne ((ramificationIdx'_eq_ramificationIdx I P hi0).trans
    (hun.ramificationIdx_eq_one hover))

/-- Only take primes which cannot contribute to the transposition count. -/
def factors (n : ℕ) := (Finset.range (n+1)).filter fun q ↦ q.Prime ∧ q % 3 ≠ 2

def rad (n : ℕ) := ∏ q ∈ factors n, q

lemma factors_prime {n q : ℕ} (h : q ∈ factors n) : q.Prime := (Finset.mem_filter.mp h).2.1

lemma rad_sq (n : ℕ) : Squarefree (rad n) := by
  simpa only [rad, Nat.primeFactors_prod (s := factors n) (fun _ h ↦ factors_prime h)] using
    Nat.squarefree_prod_primeFactors (rad n)

lemma rad_dvd {n q : ℕ} (hq : q.Prime) (hle : q ≤ n) (hm : q % 3 ≠ 2) : q ∣ rad n :=
  Finset.dvd_prod_of_mem (fun i ↦ i) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hq, hm⟩ : q ∈ factors n)

lemma rad_good {n q : ℕ} (hq : q.Prime) (hm : q % 3 = 2) : ¬ q ∣ 3 * rad n := by
  have hne : q ≠ 3 := by omega
  have hc : q.Coprime (rad n) := Nat.Coprime.prod_right fun i hi ↦
    (Nat.coprime_primes hq (factors_prime hi)).mpr fun e ↦
      (Finset.mem_filter.mp hi).2.2 (e ▸ hm)
  exact hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hq (by decide : Nat.Prime 3)).mpr hne
    ).mul_right hc)

lemma rad_upper {n : ℕ} (hn : 1 ≤ n) : rad n ≤ n ^ (n+1) := by
  have hcard : (factors n).card ≤ n + 1 := by
    simpa [factors] using Finset.card_filter_le (Finset.range (n + 1)) (fun q ↦ q.Prime ∧ q % 3 ≠ 2)
  exact (Finset.prod_le_pow_card (factors n) id n (fun _ h ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1))).trans
      (Nat.pow_le_pow_right hn hcard)

end TLMC.P00000000022
