import FairBinomial
import BinomialReal

open scoped BigOperators
open FiniteCoupling BinomialCertificate
namespace FinalBinomial

theorem range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append,
      ih, List.map_singleton, List.sum_singleton, Finset.sum_range_succ]

theorem fair_eq (k a : ℕ) (hk : 0 < k) (ha : a ≤ k) :
    (integerSum k a : ℝ) =
      (k:ℝ) * (∑ r : Fin k → Bool, max ((1-(a:ℝ)/k)*totalSign r-a) 0) := by
  rw [as_binomial_sum, range_sum, Nat.cast_sum, FairBinomial.sum_sign (fun t => max ((1-(a:ℝ)/k)*t-a) 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold weight
  rw [Nat.cast_mul, factor_cast ha hk]
  ring

end FinalBinomial
