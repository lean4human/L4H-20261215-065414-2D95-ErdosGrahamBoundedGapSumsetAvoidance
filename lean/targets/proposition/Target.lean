import Mathlib

open scoped BigOperators

def erdosGrahamFoldSumset (k : ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {n | ∃ indices : Fin k → ℕ, n = ∑ j, a (indices j)}

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∀ b : ℕ → ℕ, 5 ≤ b 0 → (∀ i : ℕ, 2 * b i ≤ b (i + 1)) →
      ∃ a : ℕ → ℕ, 0 < a 0 ∧
        (∀ i : ℕ, a i + 2 ≤ a (i + 1) ∧ a (i + 1) ≤ a i + 3) ∧
        Disjoint (erdosGrahamFoldSumset k a) (Set.range b)
