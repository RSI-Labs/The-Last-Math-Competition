import Estimates
import Approx
import Bilinear
import Vaughan
import Unweight

/-! A quantitative prime-time Birkhoff theorem for rotations of the unit circle. -/

noncomputable section
open Real Filter Finset Asymptotics
open scoped NNReal
namespace TLMC.P00000000076

/-- Average along prime times up to and including N. -/
def primeMean (a : ℝ) (f : Torus → ℝ) (x : Torus) (N : ℕ) : ℝ :=
  (∑ p ∈ primesTo N, f (x + p • (a : Torus))) / (primesTo N).card

/-- Average along every positive time up to and including N. -/
def fullMean (a : ℝ) (f : Torus → ℝ) (x : Torus) (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, f (x + n • (a : Torus))) / N

def discrepancy (a : ℝ) (f : Torus → ℝ) (x : Torus) (N : ℕ) : ℝ :=
  primeMean a f x N - fullMean a f x N

set_option maxRecDepth 4000
set_option exponentiation.threshold 1100

lemma complete_bound {T k : ℕ} {a c : ℝ} (hc : 0 < c)
    (ha : ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|)
    (ht : 2 ≤ T) (hT : 1 ≤ c * (T:ℝ)^2) (hk : 1 ≤ k) (hk' : k ≤ T^2)
    (N : ℕ) : ‖∑ m ∈ Icc 1 N, phase a k ^ m‖ ≤ 100000 * (T:ℝ)^982 := by
  have hg := geo_phase hc ha hT hk hk' 0 1 le_rfl (by simp) N
  simp only [one_mul] at hg
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  exact hg.trans ((pow_le_pow_right₀ ht' (by decide : 0+4 ≤ 982)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))

lemma prime_bound {T k N : ℕ} {a c : ℝ} (hc : 0 < c)
    (ha : ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|)
    (ht : 2 ≤ T) (hT : 1 ≤ c * (T:ℝ)^2) (hk : 1 ≤ k) (hk' : k ≤ T^2)
    (hhi : N ≤ T^1000) (hlog : log ((T:ℝ)^1000) ≤ (T:ℝ)^2)
    (htau : ∀ m : ℕ, m ≤ T^1000 → (m.divisors.card : ℝ) ≤ (T:ℝ)^2) :
    ‖∑ p ∈ primesTo N, phase a k ^ p‖ ≤ 100000 * (T:ℝ)^982 := by
  have hz := phase_norm a k
  apply unweight T N ht hhi _ hz
  intro X hX
  have hx := hX.trans hhi
  exact vaughan T X ht hx hlog htau _ hz (geo_phase hc ha hT hk hk' 200)
    (bilinear T X ht hx _ hz (geo_phase hc ha hT hk hk' 48))

lemma small_parameter {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, 1 ≤ c * (T:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / c))] with T hT h
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  rw [mul_comm, ← div_le_iff₀ hc]
  exact le_trans h (by nlinarith)

lemma simple_rate {K : ℝ≥0} {T : ℕ} (ht : 0 < T) :
    100 * (K:ℝ) * (1 / Real.sqrt (↑(T^2 : ℕ) : ℝ) + (↑(T^2 : ℕ) : ℝ)^2 *
      (1 / (T:ℝ)^5)) = 200 * (K:ℝ) * (1 / (T:ℝ)) := by
  have hp : (0:ℝ) < T := by exact_mod_cast ht
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem uniform_bound (a : ℝ) (ha : BadlyApproximable a) (f : Torus → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) : ∀ᶠ N in atTop, ∀ x : Torus,
      |discrepancy a f x N| ≤ 200 * (K:ℝ) * (1 / (scale N : ℝ)) := by
  obtain ⟨c, hc, h⟩ := ha
  filter_upwards [eventually_ge_atTop 4, scale_top.eventually (eventually_ge_atTop 200000),
    scale_top.eventually (eventually_ge_atTop (2^1000)), scale_top.eventually tau_eventually,
    scale_top.eventually (small_parameter hc)] with N hn ht hb htau hT
  intro x
  let T := scale N
  change 200000 ≤ T at ht
  have ht2 : 2 ≤ T := by omega
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  obtain ⟨hhi, hlo⟩ := scale_bounds N hn hb
  have hlog := scale_log (T := T) (by omega)
  have hpc := many_primes ht2 hn hlo hhi hlog
  have hi : (Icc 1 N).card = N := by simp
  have hfc : (T:ℝ)^996 ≤ ((Icc 1 N).card : ℝ) := by
    rw [hi]
    exact (pow_le_pow_right₀ ht' (by decide : 996 ≤ 999)).trans hlo
  have hsp : (primesTo N).Nonempty := by
    have hpos : (0:ℝ) < (primesTo N).card := lt_of_lt_of_le (by positivity) hpc
    exact card_pos.mp (by exact_mod_cast hpos)
  have hst : (Icc 1 N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have he : 0 ≤ 1 / (T:ℝ)^5 := by positivity
  have hfreq (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ T^2) :
      ‖(∑ n ∈ primesTo N, phase a k ^ n) / ((primesTo N).card : ℂ) -
        (∑ n ∈ Icc 1 N, phase a k ^ n) / ((Icc 1 N).card : ℂ)‖ ≤ 1 / (T:ℝ)^5 := by
    have hp := norm_average ht hpc (prime_bound hc h ht2 hT hk hk' hhi hlog htau)
    have hf' := norm_average ht hfc (complete_bound hc h ht2 hT hk hk' N)
    exact (norm_sub_le _ _).trans ((add_le_add hp hf').trans (le_of_eq (add_halves _)))
  have bound := approx_means f hf x (a : Torus) (primesTo N) (Icc 1 N) hsp hst
    (T^2) (Nat.one_le_pow 2 T (by omega)) (1 / (T:ℝ)^5) he hfreq
  rw [hi, simple_rate (by omega : 0 < T)] at bound
  exact bound

/-- Prime-time and full-time Birkhoff means differ by O(N^(-1/2000) / log N). -/
theorem main (a : ℝ) (ha : BadlyApproximable a) (f : Torus → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : Torus) :
    discrepancy a f x =O[atTop] (fun N : ℕ ↦ (N:ℝ)^(-(1/2000:ℝ)) / Real.log N) := by
  refine isBigO_iff.mpr ⟨200 * (K:ℝ) * 2000, ?_⟩
  filter_upwards [uniform_bound a ha f hf, eventually_ge_atTop 4] with N h hn
  rw [Real.norm_eq_abs, mul_assoc (200 * (K:ℝ))]
  refine (h x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (scale_decay hn).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end TLMC.P00000000076
