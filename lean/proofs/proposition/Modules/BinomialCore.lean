import Mathlib

namespace BinomialCertificate

def summandFactor (n alpha j : ℕ) := (n-alpha)*(2*j-n)-alpha*n

def summed (n alpha : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | remaining+1, j, c, acc =>
    summed n alpha remaining (j+1) (c*(n-j)/(j+1))
      (acc + c * summandFactor n alpha j)

def integerSum (n alpha : ℕ) := summed n alpha (n+1) 0 1 0

def advance (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | steps+1, j, c => advance n steps (j+1) (c*(n-j)/(j+1))

/-- Splitting the recurrence after a fixed number of iterations. -/
theorem summed_split (n alpha m l j c acc : ℕ) :
    summed n alpha (m+l) j c acc =
      summed n alpha l (j+m) (advance n m j c) (summed n alpha m j c acc) := by
  induction m generalizing j c acc with
  | zero => simp [advance, summed]
  | succ m ih =>
    rw [show m+1+l = (m+l)+1 by omega]
    simp only [summed, advance]
    rw [ih, show j+1+m = j+(m+1) by omega]

theorem next_choose (n j : ℕ) :
    n.choose j * (n-j)/(j+1) = n.choose (j+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def weight (n alpha j : ℕ) := n.choose j * summandFactor n alpha j

theorem sum_rec_general (n alpha remaining j acc : ℕ) :
    summed n alpha remaining j (n.choose j) acc =
      acc + ((List.range' j remaining).map (weight n alpha)).sum := by
  induction remaining generalizing j acc with
  | zero => simp [summed]
  | succ remaining ih =>
    have step := ih (j+1) (acc + weight n alpha j)
    calc
      summed n alpha (remaining+1) j (n.choose j) acc =
          summed n alpha remaining (j+1) (n.choose (j+1)) (acc+weight n alpha j) := by
        rw [summed, next_choose]
        rfl
      _ = acc+weight n alpha j+((List.range' (j+1) remaining).map (weight n alpha)).sum := step
      _ = acc+((List.range' j (remaining+1)).map (weight n alpha)).sum := by
        rw [List.range'_succ, List.map_cons, List.sum_cons]
        exact Nat.add_assoc _ _ _

theorem as_binomial_sum (n alpha : ℕ) :
    integerSum n alpha = ((List.range (n+1)).map (weight n alpha)).sum := by
  have h := sum_rec_general n alpha (n+1) 0 0
  rw [Nat.choose_zero_right, Nat.zero_add, ← List.range_eq_range'] at h
  exact h

end BinomialCertificate
