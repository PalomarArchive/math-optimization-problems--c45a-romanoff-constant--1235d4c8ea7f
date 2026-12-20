module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Canonical definitions for the Lean 4.36.0 formalization of a lower bound
`d >= 10834 / 100000 = 0.10834` on Romanoff's constant (`C_45a`), strictly
beating the live unstarred baseline `0.107648` while avoiding the disproved
Pintz (2006) Lemma 2'' bound `R_0 < 1.93656` by using only the published
Khalfalah-Pintz (2006) Theorem 2 bound `R_0 <= 1.93780`.
-/

namespace RomanoffC45aLB

/-- Residue modulus `L = 3 * 5 * 7 * 11 * 13 * 17 * 31 = 7,912,905`. -/
def L_MOD : ℕ := 7912905

/-- Euler totient `phi(L) = 2 * 4 * 6 * 10 * 12 * 16 * 30 = 2,764,800`. -/
def PHI_L : ℕ := 2764800

/-- Common period `PER = lcm_{p | L} ord_p(2) = 120`. -/
def PER : ℕ := 120

/-- The 16 positive divisors of `PER = 120` in ascending order. -/
def div120 (i : Fin 16) : ℕ :=
  match i.val with
  | 0 => 1  | 1 => 2  | 2 => 3  | 3 => 4
  | 4 => 5  | 5 => 6  | 6 => 8  | 7 => 10
  | 8 => 12 | 9 => 15 | 10 => 20 | 11 => 24
  | 12 => 30 | 13 => 40 | 14 => 60 | _ => 120

/-- Multiplicative Romanoff weight `f(m) = prod_{p | m} 1 / (p - 2)`. -/
def romanoffWeight (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)

/-- Individual Romanoff series term `f(m) / ord_m(2)`. -/
noncomputable def romanoffTerm (m : ℕ) : ℚ :=
  romanoffWeight m / (orderOf (2 : ZMod m) : ℚ)

/-- Exponent `c (mod 120)` is admissible for residue class `k (mod L)` iff
`k ≠ 2^c (mod p)` for every prime `p | L`. -/
def isGoodRes (k : Fin L_MOD) (c : Fin PER) : Prop :=
  (k.val : ZMod 3) ≠ 2 ^ c.val ∧
  (k.val : ZMod 5) ≠ 2 ^ c.val ∧
  (k.val : ZMod 7) ≠ 2 ^ c.val ∧
  (k.val : ZMod 11) ≠ 2 ^ c.val ∧
  (k.val : ZMod 13) ≠ 2 ^ c.val ∧
  (k.val : ZMod 17) ≠ 2 ^ c.val ∧
  (k.val : ZMod 31) ≠ 2 ^ c.val

instance instDecidableIsGoodRes (k : Fin L_MOD) (c : Fin PER) : Decidable (isGoodRes k c) :=
  inferInstanceAs (Decidable (
    (k.val : ZMod 3) ≠ 2 ^ c.val ∧
    (k.val : ZMod 5) ≠ 2 ^ c.val ∧
    (k.val : ZMod 7) ≠ 2 ^ c.val ∧
    (k.val : ZMod 11) ≠ 2 ^ c.val ∧
    (k.val : ZMod 13) ≠ 2 ^ c.val ∧
    (k.val : ZMod 17) ≠ 2 ^ c.val ∧
    (k.val : ZMod 31) ≠ 2 ^ c.val))

/-- Count `G_k` of admissible exponents `c in Fin 120` for residue class `k`. -/
def goodCount (k : Fin L_MOD) : ℕ :=
  ((Finset.univ : Finset (Fin PER)).filter (fun c => isGoodRes k c)).card

/-- Quadratic congruence sum `S_{k, g} = sum_{r < g} |{c in G_k : c ≡ r (mod g)}|^2`. -/
def sqSum (k : Fin L_MOD) (g : ℕ) : ℕ :=
  ∑ r ∈ Finset.range g,
    (((Finset.univ : Finset (Fin PER)).filter (fun c => isGoodRes k c ∧ c.val % g = r)).card) ^ 2

/-- Sieve Euler factor `prod_{p | L} (p - 1) / (p - 2)`. -/
noncomputable def P_ELL : ℝ :=
  (2 * 4 * 6 * 10 * 12 * 16 * 30 : ℝ) / (1 * 3 * 5 * 9 * 11 * 15 * 29 : ℝ)

/-- Target theorem: given the three published analytic inputs —
(1) Wrench (1961) twin-prime constant bound `C_0 <= 0.66016181585`,
(2) Khalfalah-Pintz (2006) Theorem 2 bound `R_0 <= 1.93780` (avoiding Pintz 2006 Lemma 2''),
(3) Elsholtz-Schlage-Puchta (2018) `CAP = 8` moment lower bound with Mathlib `Real.log 2` —
Romanoff's lower density satisfies `d >= 10834 / 100000 = 0.10834`. -/
def TargetStatement : Prop :=
  ∀ (d C0 : ℝ) (Btrue : Fin 16 → ℝ),
    (0 < C0 ∧ C0 ≤ (66016181585 : ℝ) / 100000000000) →
    (∀ (S_cop S_all : Finset ℕ),
      S_cop ⊆ S_all →
      (∀ m ∈ S_all, 0 < m ∧ Odd m ∧ Squarefree m) →
      (∀ m ∈ S_cop, Nat.Coprime m L_MOD) →
      (∀ m ∈ S_all \ S_cop, ¬ Nat.Coprime m L_MOD) →
      (∀ i : Fin 16,
        ∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = div120 i),
          ((romanoffWeight m : ℝ) * (div120 i : ℝ) / (orderOf (2 : ZMod m) : ℝ)) ≤ Btrue i) ∧
      ∑ i : Fin 16,
        (Btrue i - ∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = div120 i),
          ((romanoffWeight m : ℝ) * (div120 i : ℝ) / (orderOf (2 : ZMod m) : ℝ))) / (div120 i : ℝ) +
        ∑ m ∈ S_all, (romanoffTerm m : ℝ) ≤ (193780 : ℝ) / 100000) →
    (∀ (j : Fin L_MOD → ℕ), (∀ k, 1 ≤ j k) →
      let kap : ℝ := C0 * P_ELL / ((PER : ℝ) * Real.log 2)
      let nu : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * Real.log 2)
      (1 / (L_MOD : ℝ)) * ∑ k : Fin L_MOD,
        ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
         (8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1))) *
           ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ)) * nu ≤ d) →
    (10834 : ℝ) / 100000 ≤ d

end RomanoffC45aLB

/-- Target theorem certifying `d >= 10834 / 100000 = 0.10834` for Romanoff's constant. -/
theorem solution : RomanoffC45aLB.TargetStatement := by
  sorry
