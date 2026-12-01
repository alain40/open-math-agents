import Mathlib

/-!
# A252594: Records in A072994.

Source: https://oeis.org/A252594
Credit: @alain40

The OEIS entry introduces the function in the comment
/Consider the function f(n) = the number of positive integers k < n such that k^n (mod n) == 1/
and states the conjecture /f(x)/x -> 5/12/.
This file states exactly that conjecture: the density of the solutions of k^n = 1 (mod n)
among the positive k < n tends to 5/12.

Reading of the source: x ranges over the positive integers and the limit is taken as x -> infinity,
which is the standard reading of a density statement in the OEIS.

Nothing is proved here: the body of `main` stays `sorry`.
-/

namespace OMA.S_oeis_a252594

/-- The number of positive integers `k < n` such that `k ^ n ≡ 1 (mod n)`:
the function `f` defined in the comment of A252594. -/
def f (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => 0 < k ∧ k ^ n ≡ 1 [MOD n])).card

/-- A252594: the density `f(x)/x` of these solutions tends to `5/12`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (f n : ℚ) / (n : ℚ)) Filter.atTop (nhds (5 / 12)) := by
  sorry

end OMA.S_oeis_a252594
