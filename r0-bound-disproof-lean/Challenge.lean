module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

/-!
Definitions for a finite-subsum certificate contradicting the bound on the
auxiliary series `R_0 = sum_{m >= 1, odd, squarefree} f(m) / ord_m(2)`
implied by Pintz (2006), Lemma 2'' (`C_0 * R_0 < 1.2784421041`) together
with `C_0 > 0.6601618158` (external to Lean).
-/

namespace RomanoffR0Disproof

/-- Multiplicative Romanoff weight `f(m) = prod_{p | m} 1 / (p - 2)`. -/
def romanoffWeight (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)

/-- Individual Romanoff series term `f(m) / ord_m(2)`. -/
noncomputable def romanoffTerm (m : ℕ) : ℚ :=
  romanoffWeight m / (orderOf (2 : ZMod m) : ℚ)

/-- Finite-subsum condition: existence of a finite set `S` of positive odd
squarefree integers whose sum exceeds `193656/100000`. -/
def TargetStatement : Prop :=
  ∃ S : Finset ℕ,
    (∀ m ∈ S, 0 < m ∧ Odd m ∧ Squarefree m) ∧
    (193656 : ℚ) / 100000 < ∑ m ∈ S, romanoffTerm m

end RomanoffR0Disproof

/-- Target statement for the finite-subsum certificate (Comparator placeholder). -/
theorem solution : RomanoffR0Disproof.TargetStatement := by
  sorry
