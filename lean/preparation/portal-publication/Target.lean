import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def covering {n : ℕ} (F : Family n) : Prop :=
  ∀ x : Fin n, ∃ A ∈ F, x ∈ A

def unionDeficitAtLeast {n : ℕ} (F : Family n) (r d : ℕ) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    ((Finset.univ.biUnion A).card : ℕ) + d ≤ n

def wishpool_target_prop : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∀ F : Family n,
    covering F → unionDeficitAtLeast F r 1 →
    2 ^ (r + 1) * F.card ≤ (r + 2) * 2 ^ n
