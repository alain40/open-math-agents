import Mathlib

/-!
# OEIS A051237: the lexicographically earliest prime pyramid

Row `n` of the pyramid is a permutation of `1, …, n` that begins with `1`, ends with `n`, and in
which the sum of any two adjacent entries is prime.

Charles R. Greathouse IV's comment of May 18 2011 reads: "Assuming Dickson's conjecture (or the
later Hardy-Littlewood Conjecture B), no backtracking is needed: if the first n-2 elements in each
row are chosen greedily, a penultimate member can be chosen such that its sums are prime."

Dickson's conjecture itself is unprovable with current mathematics, so `main` states the comment's
conditional form: assuming `Dickson`, every row may be built by taking the first `n - 2` entries
greedily and then choosing a penultimate member, without ever backtracking.
-/

namespace OMA.S_oeis_a051237

/-- Dickson's conjecture: for linear forms `a i * n + b i` with positive leading coefficients and no
fixed prime divisor, there are infinitely many `n` at which every form takes a prime value. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, (a i * n + b i) % p ≠ 0) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

/-- `RowValid n l`: `l` is a row of the prime pyramid of order `n`, i.e. a permutation of
`1, …, n` that begins with `1`, ends with `n`, and whose adjacent sums are all prime. -/
def RowValid (n : ℕ) (l : List ℕ) : Prop :=
  l.Perm (List.range (n + 1)).tail ∧
    l.head? = some 1 ∧ l.getLast? = some n ∧
    ∀ (i : ℕ) (h : i + 1 < l.length),
      (l.get ⟨i, Nat.lt_of_succ_lt h⟩ + l.get ⟨i + 1, h⟩).Prime

/-- `GreedyPrefix n p`: `p` is a prefix of the greedy construction of row `n` — it is empty or
starts with `1`, has no repetitions, stays inside `1, …, n`, and each entry after the first is the
least number of `1, …, n` unused so far whose sum with its predecessor is prime. -/
def GreedyPrefix (n : ℕ) (p : List ℕ) : Prop :=
  (p = [] ∨ p.head? = some 1) ∧ p.Nodup ∧ (∀ x ∈ p, 1 ≤ x ∧ x ≤ n) ∧
    ∀ (i : ℕ) (h : i + 2 ≤ p.length),
      p.get ⟨i + 1, by omega⟩ =
        sInf {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ m ∉ p.take (i + 1) ∧
          (p.get ⟨i, by omega⟩ + m).Prime}

/-- A051237, conditional on Dickson's conjecture: the greedy choice of the first `n - 2` entries of
row `n` always extends to a full row, so no backtracking is needed. -/
theorem main :
    Dickson → ∀ n : ℕ, 2 ≤ n → ∃ l : List ℕ, GreedyPrefix n (l.take (n - 2)) ∧ RowValid n l := by
  sorry

end OMA.S_oeis_a051237
