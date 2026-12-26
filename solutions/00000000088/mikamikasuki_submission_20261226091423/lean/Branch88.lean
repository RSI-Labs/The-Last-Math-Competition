import Foliation88
namespace Period88

/-- Real coordinates of complex squaring. -/
def sqCoord (z : ℝ × ℝ) : ℝ × ℝ := (z.1^2-z.2^2,2*z.1*z.2)

def powerCoord (z : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let w := powerCoord z n
           (w.1*z.1-w.2*z.2,w.1*z.2+w.2*z.1)

theorem branch_abs {u v : ℝ × ℝ} (h : sqCoord u = sqCoord v) :
    |u.1| = |v.1| := by
  have h1 : u.1^2-u.2^2 = v.1^2-v.2^2 := congrArg Prod.fst h
  have h2 : 2*u.1*u.2 = 2*v.1*v.2 := congrArg Prod.snd h
  have hr : (u.1^2+u.2^2)^2 = (v.1^2+v.2^2)^2 := by
    calc
      _ = (u.1^2-u.2^2)^2 + (2*u.1*u.2)^2 := by ring
      _ = _ := by rw [h1,h2]; ring
  have he : u.1^2+u.2^2 = v.1^2+v.2^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h'|h'
    · exact h'
    · nlinarith [sq_nonneg u.1,sq_nonneg u.2,sq_nonneg v.1,sq_nonneg v.2]
  exact abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith))
end Period88
