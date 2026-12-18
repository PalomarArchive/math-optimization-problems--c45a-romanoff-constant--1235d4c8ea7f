module

public import R0.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace RomanoffR0Disproof


theorem isStrictlyInc_cons_lt : ∀ {a : ℕ} {l : List ℕ},
    isStrictlyInc (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (isStrictlyInc_cons_lt h.2 x hx')

theorem isStrictlyInc_tail : ∀ {a : ℕ} {l : List ℕ},
    isStrictlyInc (a :: l) = true → isStrictlyInc l = true
  | _, [], _ => rfl
  | _, _ :: _, h => by
    simp only [isStrictlyInc, Bool.and_eq_true] at h
    exact h.2

theorem isStrictlyInc_nodup : ∀ {l : List ℕ}, isStrictlyInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons]
    refine ⟨fun ha => lt_irrefl a (isStrictlyInc_cons_lt h a ha),
            isStrictlyInc_nodup (isStrictlyInc_tail h)⟩

theorem isDisjointSorted_sound : ∀ {l₁ l₂ : List ℕ},
    isStrictlyInc l₁ = true → isStrictlyInc l₂ = true →
    isDisjointSorted l₁ l₂ = true → List.Disjoint l₁ l₂
  | [], _, _, _, _ => fun _ hx _ => by cases hx
  | _ :: _, [], _, _, _ => fun _ _ hy => by cases hy
  | a :: as, b :: bs, h1, h2, hdisj => by
    unfold isDisjointSorted at hdisj
    by_cases hab : a == b
    · simp [hab] at hdisj
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hdisj
      have hne : a ≠ b := by simpa using hab
      split_ifs at hdisj with hlt
      · have ih := isDisjointSorted_sound (isStrictlyInc_tail h1) h2 hdisj
        intro x hx hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hne rfl
          · have hbx := isStrictlyInc_cons_lt h2 x hy'
            omega
        · exact ih hx' hy
      · have ih := isDisjointSorted_sound h1 (isStrictlyInc_tail h2) hdisj
        intro x hx hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hne rfl
          · have hax := isStrictlyInc_cons_lt h1 x hx'
            omega
        · exact ih hx hy'


theorem smallPrimes_inc : isStrictlyInc smallPrimes = true := by decide

theorem mem_smallPrimes_of_prime_lt_420 {q : ℕ} (hq : q < 420) (hpr : Nat.Prime q) :
    q ∈ smallPrimes := by
  have hcheck : ∀ base, ((List.range 60).all (fun j =>
      let n := base + j
      n < 2 ||
      (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) ||
      (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) ||
      (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) ||
      smallPrimes.contains n) = true) →
      ∀ j < 60, Nat.Prime (base + j) → (base + j) ∈ smallPrimes := by
    intro base hall j hj hprime
    have h1 := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
    have hndvd : ∀ d : ℕ, d.Prime → d < base + j → ¬ ((base + j) % d == 0) = true := by
      intro d hd hlt hmod
      have hdvd : d ∣ base + j := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      rcases hprime.eq_one_or_self_of_dvd d hdvd with h1' | h2'
      · exact hd.ne_one h1'
      · omega
    have hge2 : ¬ base + j < 2 := by have := hprime.two_le; omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h1
    rcases h1 with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact absurd h hge2
    · exact absurd h.2 (hndvd 2 (by decide) h.1)
    · exact absurd h.2 (hndvd 3 (by decide) h.1)
    · exact absurd h.2 (hndvd 5 (by decide) h.1)
    · exact absurd h.2 (hndvd 7 (by decide) h.1)
    · exact absurd h.2 (hndvd 11 (by decide) h.1)
    · exact absurd h.2 (hndvd 13 (by decide) h.1)
    · exact absurd h.2 (hndvd 17 (by decide) h.1)
    · exact absurd h.2 (hndvd 19 (by decide) h.1)
    · exact h
  have hb0 : (List.range 60).all (fun j => let n := 0 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb1 : (List.range 60).all (fun j => let n := 60 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb2 : (List.range 60).all (fun j => let n := 120 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb3 : (List.range 60).all (fun j => let n := 180 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb4 : (List.range 60).all (fun j => let n := 240 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb5 : (List.range 60).all (fun j => let n := 300 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  have hb6 : (List.range 60).all (fun j => let n := 360 + j; n < 2 || (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) || (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) || (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0) || smallPrimes.contains n) = true := by decide
  by_cases h0 : q < 60
  · simpa using hcheck 0 hb0 q h0 (by simpa using hpr)
  · by_cases h1 : q < 120
    · have := hcheck 60 hb1 (q - 60) (by omega) (by convert hpr using 1; omega)
      convert this using 1; omega
    · by_cases h2 : q < 180
      · have := hcheck 120 hb2 (q - 120) (by omega) (by convert hpr using 1; omega)
        convert this using 1; omega
      · by_cases h3 : q < 240
        · have := hcheck 180 hb3 (q - 180) (by omega) (by convert hpr using 1; omega)
          convert this using 1; omega
        · by_cases h4 : q < 300
          · have := hcheck 240 hb4 (q - 240) (by omega) (by convert hpr using 1; omega)
            convert this using 1; omega
          · by_cases h5 : q < 360
            · have := hcheck 300 hb5 (q - 300) (by omega) (by convert hpr using 1; omega)
              convert this using 1; omega
            · have := hcheck 360 hb6 (q - 360) (by omega) (by convert hpr using 1; omega)
              convert this using 1; omega

theorem checkNoSmallDiv_sound {n : ℕ} : ∀ {ds : List ℕ},
    isStrictlyInc ds = true → checkNoSmallDiv n ds = true →
    ∀ d ∈ ds, d * d ≤ n → ¬ d ∣ n
  | [], _, _, _, hd, _ => by cases hd
  | a :: as, hinc, hchk, d, hd, hsq => by
    unfold checkNoSmallDiv at hchk
    by_cases hgt : a * a > n
    · rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have had : a < d := isStrictlyInc_cons_lt hinc d hd'
        have : a * a ≤ d * d := Nat.mul_le_mul (Nat.le_of_lt had) (Nat.le_of_lt had)
        omega
    · simp only [hgt, ↓reduceIte] at hchk
      by_cases hmod : (n % a == 0) = true
      · simp [hmod] at hchk
      · simp only [hmod] at hchk
        rcases List.mem_cons.mp hd with rfl | hd'
        · intro hdvd
          have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (by simp [this])
        · exact checkNoSmallDiv_sound (isStrictlyInc_tail hinc) hchk d hd' hsq

theorem isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h2, hlt⟩, hchk⟩
  by_contra hnp
  let q := n.minFac
  have hqp : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ n := Nat.minFac_dvd n
  have hqsq : q * q ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqle420 : q ≤ 420 := by
    by_contra hgt
    have : 421 * 421 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqne420 : q ≠ 420 := by
    intro heq
    rw [heq] at hqp
    have h2dvd : 2 ∣ 420 := ⟨210, rfl⟩
    rcases hqp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · omega
  have hqlt420 : q < 420 := by omega
  have hqmem : q ∈ smallPrimes := mem_smallPrimes_of_prime_lt_420 hqlt420 hqp
  exact checkNoSmallDiv_sound smallPrimes_inc hchk q hqmem hqsq hqdvd


theorem powModAux_eq : ∀ (fuel base exp m acc : ℕ),
    exp < fuel → 1 < m → acc < m →
    powModAux fuel base exp m acc = (acc * base ^ exp) % m
  | 0, _, exp, _, _, hlt, _, _ => by omega
  | fuel + 1, base, exp, m, acc, hlt, hm, hacc => by
    unfold powModAux
    by_cases h0 : exp == 0
    · have he0 : exp = 0 := by simpa using h0
      subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have hne0 : exp ≠ 0 := by simpa using h0
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : exp / 2 < fuel := by omega
      have hacc'_lt : (if (exp % 2 == 1) = true then acc * base % m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hacc
      rw [powModAux_eq fuel ((base * base) % m) (exp / 2) m _ hdiv_lt hm hacc'_lt]
      have hexp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      have hpow_mod : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← sq, ← pow_mul]
      rcases Nat.mod_two_eq_zero_or_one exp with heven | hodd
      · simp only [heven, beq_iff_eq, zero_ne_one, ↓reduceIte]
        rw [Nat.mul_mod, hpow_mod, hsq, ← Nat.mul_mod]
        have heq : 2 * (exp / 2) = exp := by omega
        rw [heq]
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, hpow_mod, hsq, ← Nat.mul_mod]
        have : acc * base * base ^ (2 * (exp / 2)) = acc * base ^ exp := by
          conv_rhs => rw [hexp, hodd, pow_add, pow_one]
          ring
        rw [this]

theorem powMod_eq {a e m : ℕ} (hm : 1 < m) : powMod a e m = a ^ e % m := by
  unfold powMod
  have hnot : ¬ m ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  rw [powModAux_eq (e + 1) (a % m) e m 1 (by omega) hm (by omega)]
  rw [one_mul, ← Nat.pow_mod]

theorem dvd_two_pow_sub_one_of_powMod {p t : ℕ} (hp : 1 < p) (h : powMod 2 t p = 1) :
    p ∣ 2 ^ t - 1 := by
  rw [powMod_eq hp] at h
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [Nat.dvd_iff_mod_eq_zero]
  have hadd : (2 ^ t - 1) + 1 = 2 ^ t := Nat.sub_add_cancel h1
  have hmod : ((2 ^ t - 1) % p + 1 % p) % p = 2 ^ t % p := by
    rw [← Nat.add_mod, hadd]
  rw [h, Nat.mod_eq_of_lt hp] at hmod
  have hlt : (2 ^ t - 1) % p < p := Nat.mod_lt _ (by omega)
  by_cases h0 : (2 ^ t - 1) % p = 0
  · exact h0
  · have hsum_lt : (2 ^ t - 1) % p + 1 ≤ p := by omega
    by_cases hEq : (2 ^ t - 1) % p + 1 = p
    · rw [hEq, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

theorem isGoodPrimeOrd_sound {p t : ℕ} (h : isGoodPrimeOrd p t = true) :
    2 < p ∧ 0 < t ∧ Nat.Prime p ∧ Odd p ∧ p ∣ 2 ^ t - 1 := by
  simp only [isGoodPrimeOrd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hp2, ht0⟩, hpr⟩, hpm⟩
  have hprime : Nat.Prime p := isPrimeFast_sound hpr
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have hdvd : p ∣ 2 ^ t - 1 := dvd_two_pow_sub_one_of_powMod (by omega) hpm
  exact ⟨hp2, ht0, hprime, hodd, hdvd⟩

theorem dvd_two_pow_sub_one_of_dvd {a b : ℕ} (h : a ∣ b) : 2 ^ a - 1 ∣ 2 ^ b - 1 := by
  rcases h with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 k

theorem orderOf_two_pos_and_le {m L : ℕ} (hL : 0 < L) (hdvd : m ∣ 2 ^ L - 1) :
    0 < orderOf (2 : ZMod m) ∧ orderOf (2 : ZMod m) ≤ L := by
  have hz : ((2 ^ L - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow : (2 : ZMod m) ^ L = 1 := by
    have hsub := congrArg (Nat.cast (R := ZMod m)) (Nat.sub_add_cancel (Nat.one_le_two_pow (n := L)))
    simp only [Nat.cast_add, Nat.cast_one, hz, zero_add, Nat.cast_pow, Nat.cast_ofNat] at hsub
    exact hsub.symm
  have hord_dvd : orderOf (2 : ZMod m) ∣ L := orderOf_dvd_of_pow_eq_one hpow
  have hne0 : orderOf (2 : ZMod m) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hord_dvd
    omega
  exact ⟨Nat.pos_of_ne_zero hne0, Nat.le_of_dvd hL hord_dvd⟩


theorem romanoffWeight_nonneg {m : ℕ} (hodd : Odd m) : 0 ≤ romanoffWeight m := by
  unfold romanoffWeight
  apply Finset.prod_nonneg
  intro p hp
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    rcases hodd with ⟨k, rfl⟩
    omega
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  have hden : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  positivity

theorem romanoffWeight_one : romanoffWeight 1 = 1 := by
  simp [romanoffWeight]

theorem romanoffWeight_mul_prime {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hndvd : ¬ p ∣ m) :
    romanoffWeight (p * m) = romanoffWeight m / ((p : ℚ) - 2) := by
  unfold romanoffWeight
  have hpf : (p * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors, Finset.singleton_union]
  have hpnotmem : p ∉ m.primeFactors := by
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)
  rw [hpf, Finset.prod_insert hpnotmem]
  ring

theorem romanoffTerm_ge_of_dvd {m L : ℕ} (hodd : Odd m) (hL : 0 < L) (hdvd : m ∣ 2 ^ L - 1) :
    romanoffWeight m / (L : ℚ) ≤ romanoffTerm m := by
  unfold romanoffTerm
  have ⟨hord_pos, hord_le⟩ := orderOf_two_pos_and_le hL hdvd
  have hw := romanoffWeight_nonneg hodd
  have hord_pos_q : (0 : ℚ) < (orderOf (2 : ZMod m) : ℚ) := by exact_mod_cast hord_pos
  have hord_le_q : (orderOf (2 : ZMod m) : ℚ) ≤ (L : ℚ) := by exact_mod_cast hord_le
  exact div_le_div_of_nonneg_left hw hord_pos_q hord_le_q

theorem nat_div_cast_le_div (a b : ℕ) : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [le_div_iff₀ hbpos]
    have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
    exact_mod_cast hmul


theorem list_getD_eq_getElem {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem list_getD_mem {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [list_getD_eq_getElem l i d h]
  exact List.getElem_mem h

def tableShapeOk (t : Table) : Prop :=
  t.length = 32 ∧ ∀ row ∈ t, row.length = 32

theorem listAddAt_length : ∀ (l : List ℕ) (c d : ℕ), (listAddAt l c d).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, c + 1, d => by simp [listAddAt, listAddAt_length xs c d]

theorem listAddAt_getD : ∀ (l : List ℕ) (c j d : ℕ),
    c < l.length → j < l.length →
    (listAddAt l c d).getD j 0 = if j = c then l.getD j 0 + d else l.getD j 0
  | [], _, _, _, hc, _ => by simp at hc
  | x :: xs, 0, 0, d, _, _ => rfl
  | x :: xs, 0, j + 1, d, _, _ => by simp [listAddAt]
  | x :: xs, c + 1, 0, d, _, _ => by simp [listAddAt]
  | x :: xs, c + 1, j + 1, d, hc, hj => by
    simp only [List.length_cons] at hc hj
    simp only [listAddAt, List.getD_cons_succ, Nat.succ.injEq]
    exact listAddAt_getD xs c j d (by omega) (by omega)

theorem tableZero_shapeOk : tableShapeOk tableZero := by
  refine ⟨by simp [tableZero], fun row hrow => ?_⟩
  simp only [tableZero, List.mem_replicate] at hrow
  rw [hrow.2]
  simp

theorem tableGet_tableZero {idx : ℕ} (hidx : idx < 1024) : tableGet tableZero idx = 0 := by
  unfold tableGet tableZero
  have hr : idx / 32 < 32 := by omega
  have hc : idx % 32 < 32 := by omega
  rw [list_getD_eq_getElem (List.replicate 32 (List.replicate 32 0)) (idx / 32) [] (by simp [hr])]
  rw [List.getElem_replicate]
  rw [list_getD_eq_getElem (List.replicate 32 0) (idx % 32) 0 (by simp [hc])]
  rw [List.getElem_replicate]

theorem tableAddAtAux_shapeOk : ∀ (t : Table) (r c d : ℕ),
    (∀ row ∈ t, row.length = 32) →
    (tableAddAtAux t r c d).length = t.length ∧
    (∀ row ∈ tableAddAtAux t r c d, row.length = 32)
  | [], _, _, _, _ => ⟨rfl, fun _ h => by cases h⟩
  | row :: rows, 0, c, d, hlen => by
    refine ⟨rfl, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hmem
    · rw [listAddAt_length]
      exact hlen row (by simp)
    · exact hlen r' (List.mem_cons_of_mem row hmem)
  | row :: rows, r + 1, c, d, hlen => by
    have ih := tableAddAtAux_shapeOk rows r c d (fun r' hr' => hlen r' (List.mem_cons_of_mem row hr'))
    refine ⟨by simp [tableAddAtAux, ih.1], fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact hlen r' (by simp)
    · exact ih.2 r' hmem

theorem tableAddAt_shapeOk {t : Table} (ht : tableShapeOk t) (idx d : ℕ) :
    tableShapeOk (tableAddAt t idx d) := by
  have h := tableAddAtAux_shapeOk t (idx / 32) (idx % 32) d ht.2
  exact ⟨by rw [tableAddAt, h.1, ht.1], h.2⟩

theorem tableAddAtAux_getD : ∀ (t : Table) (r r' c d : ℕ),
    r < t.length → r' < t.length →
    (tableAddAtAux t r c d).getD r' [] =
      if r' = r then listAddAt (t.getD r' []) c d else t.getD r' []
  | [], _, _, _, _, hr, _ => by simp at hr
  | row :: rows, 0, 0, c, d, _, _ => rfl
  | row :: rows, 0, r' + 1, c, d, _, _ => by simp [tableAddAtAux]
  | row :: rows, r + 1, 0, c, d, _, _ => by simp [tableAddAtAux]
  | row :: rows, r + 1, r' + 1, c, d, hr, hr' => by
    simp only [List.length_cons] at hr hr'
    simp only [tableAddAtAux, List.getD_cons_succ, Nat.succ.injEq]
    exact tableAddAtAux_getD rows r r' c d (by omega) (by omega)

theorem tableGet_tableAddAt {t : Table} (ht : tableShapeOk t) {idx j : ℕ}
    (hidx : idx < 1024) (hj : j < 1024) (d : ℕ) :
    tableGet (tableAddAt t idx d) j = if j = idx then tableGet t j + d else tableGet t j := by
  unfold tableGet tableAddAt
  have hr1 : idx / 32 < t.length := by rw [ht.1]; omega
  have hr2 : j / 32 < t.length := by rw [ht.1]; omega
  rw [tableAddAtAux_getD t (idx / 32) (j / 32) (idx % 32) d hr1 hr2]
  by_cases hreq : j / 32 = idx / 32
  · simp only [hreq, ↓reduceIte]
    have hrow_mem : t.getD (idx / 32) [] ∈ t := list_getD_mem t (idx / 32) [] hr1
    have hrow_len : (t.getD (idx / 32) []).length = 32 := ht.2 _ hrow_mem
    rw [listAddAt_getD _ (idx % 32) (j % 32) d (by omega) (by omega)]
    have hiff : j % 32 = idx % 32 ↔ j = idx := by omega
    simp [hiff]
  · simp only [hreq, ↓reduceIte]
    have hne : j ≠ idx := by omega
    simp [hne]

theorem tableAllPos_sound {t : Table} (h : tableAllPos t = true) :
    tableShapeOk t ∧ ∀ idx < 1024, 0 < tableGet t idx := by
  simp only [tableAllPos, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hrows⟩
  have hshape : tableShapeOk t := ⟨hlen, fun row hrow => (hrows row hrow).1⟩
  refine ⟨hshape, fun idx hidx => ?_⟩
  unfold tableGet
  have hr : idx / 32 < t.length := by rw [hlen]; omega
  have hrow_mem : t.getD (idx / 32) [] ∈ t := list_getD_mem t (idx / 32) [] hr
  have ⟨hrow_len, hrow_pos⟩ := hrows _ hrow_mem
  have hc : idx % 32 < (t.getD (idx / 32) []).length := by rw [hrow_len]; omega
  exact hrow_pos _ (list_getD_mem _ (idx % 32) 0 hc)

theorem sumDivRow_eq_sum : ∀ (b s : List ℕ) (n : ℕ),
    b.length = n → s.length = n →
    sumDivRow b s = ∑ c : Fin n, s.getD c.val 0 / b.getD c.val 0
  | [], [], 0, _, _ => by simp [sumDivRow]
  | L :: Ls, w :: ws, n + 1, hb, hs => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hs
    rw [sumDivRow, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sumDivRow_eq_sum Ls ws n hb hs]
  | [], _ :: _, _, hb, hs => by simp at hb hs; omega
  | _ :: _, [], _, hb, hs => by simp at hb hs; omega
  | [], [], _ + 1, hb, _ => by simp at hb
  | _ :: _, _ :: _, 0, hb, _ => by simp at hb

theorem sumDivTable_aux : ∀ (bs ss : Table) (m : ℕ),
    bs.length = m → ss.length = m →
    (∀ row ∈ bs, row.length = 32) → (∀ row ∈ ss, row.length = 32) →
    sumDivTable bs ss = ∑ r : Fin m, ∑ c : Fin 32,
      (ss.getD r.val []).getD c.val 0 / (bs.getD r.val []).getD c.val 0
  | [], [], 0, _, _, _, _ => by simp [sumDivTable]
  | b :: bs, s :: ss, m + 1, hb, hs, hbl, hsl => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hs
    rw [sumDivTable, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sumDivRow_eq_sum b s 32 (hbl b (by simp)) (hsl s (by simp))]
    rw [sumDivTable_aux bs ss m hb hs
      (fun r hr => hbl r (List.mem_cons_of_mem b hr))
      (fun r hr => hsl r (List.mem_cons_of_mem s hr))]
  | [], _ :: _, _, hb, hs, _, _ => by simp at hb hs; omega
  | _ :: _, [], _, hb, hs, _, _ => by simp at hb hs; omega
  | [], [], _ + 1, hb, _, _, _ => by simp at hb
  | _ :: _, _ :: _, 0, hb, _, _, _ => by simp at hb

def rcIdx (r c : Fin 32) : Fin 1024 :=
  ⟨32 * r.val + c.val, by have := r.isLt; have := c.isLt; omega⟩

theorem rcIdx_inj {r₁ c₁ r₂ c₂ : Fin 32} (h : rcIdx r₁ c₁ = rcIdx r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : 32 * r₁.val + c₁.val = 32 * r₂.val + c₂.val := congrArg Fin.val h
  have hc1 := c₁.isLt; have hc2 := c₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem sumDivTable_eq_rc {bt st : Table} (hbt : tableShapeOk bt) (hst : tableShapeOk st) :
    sumDivTable bt st = ∑ r : Fin 32, ∑ c : Fin 32,
      tableGet st (rcIdx r c).val / tableGet bt (rcIdx r c).val := by
  rw [sumDivTable_aux bt st 32 hbt.1 hst.1 hbt.2 hst.2]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  have hr : (32 * r.val + c.val) / 32 = r.val := by have := c.isLt; omega
  have hc : (32 * r.val + c.val) % 32 = c.val := by have := c.isLt; omega
  simp [tableGet, rcIdx, hr, hc]


def IsPrimeProd (P : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ Odd m ∧ Squarefree m ∧ ∀ q ∈ m.primeFactors, q ∈ P

theorem isPrimeProd_one (P : Finset ℕ) : IsPrimeProd P 1 :=
  ⟨Nat.zero_lt_one, odd_one, squarefree_one, fun _ h => by simp at h⟩

theorem isPrimeProd_mono {P Q : Finset ℕ} (hsub : P ⊆ Q) {m : ℕ} (hm : IsPrimeProd P m) :
    IsPrimeProd Q m :=
  ⟨hm.1, hm.2.1, hm.2.2.1, fun q hq => hsub (hm.2.2.2 q hq)⟩

theorem not_dvd_of_isPrimeProd {P : Finset ℕ} {p m : ℕ}
    (hp : Nat.Prime p) (hpnot : p ∉ P) (hm : IsPrimeProd P m) : ¬ p ∣ m := by
  intro hdvd
  have hmne : m ≠ 0 := by have := hm.1; omega
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hmne⟩
  exact hpnot (hm.2.2.2 p hmem)

theorem isPrimeProd_mul_prime {P : Finset ℕ} {p m : ℕ}
    (hp : Nat.Prime p) (hodd_p : Odd p) (hpnot : p ∉ P) (hm : IsPrimeProd P m) :
    IsPrimeProd (insert p P) (p * m) := by
  have hndvd : ¬ p ∣ m := not_dvd_of_isPrimeProd hp hpnot hm
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hsqf : Squarefree (p * m) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hm.2.2.1⟩
  have hmne : m ≠ 0 := by have := hm.1; omega
  refine ⟨Nat.mul_pos hp.pos hm.1, hodd_p.mul hm.2.1, hsqf, ?_⟩
  intro q hq
  rw [Nat.primeFactors_mul hp.ne_zero hmne, hp.primeFactors, Finset.singleton_union] at hq
  rcases Finset.mem_insert.mp hq with rfl | hqm
  · exact Finset.mem_insert_self q P
  · exact Finset.mem_insert_of_mem (hm.2.2.2 q hqm)

def ValidFamily (P : Finset ℕ) (bt st : Table) (fam : Fin 1024 → Finset ℕ) : Prop :=
  tableShapeOk st ∧
  (∀ i, ∀ m ∈ fam i, IsPrimeProd P m ∧ m ∣ 2 ^ (tableGet bt i.val) - 1) ∧
  (∀ i j, i ≠ j → Disjoint (fam i) (fam j)) ∧
  (∀ i, ((tableGet st i.val : ℚ) / (SCALE : ℚ)) ≤ ∑ m ∈ fam i, romanoffWeight m)

def ValidState (P : Finset ℕ) (bt st : Table) : Prop :=
  ∃ fam, ValidFamily P bt st fam

theorem initState_valid {bt : Table} (hbt0 : tableGet bt 0 = 1) :
    ValidState ∅ bt (tableAddAt tableZero 0 SCALE) := by
  let fam : Fin 1024 → Finset ℕ := fun i => if i.val = 0 then {1} else ∅
  refine ⟨fam, tableAddAt_shapeOk tableZero_shapeOk 0 SCALE, ?_, ?_, ?_⟩
  · intro i m hm
    by_cases h0 : i.val = 0
    · simp only [fam, h0, ↓reduceIte, Finset.mem_singleton] at hm
      subst hm
      rw [h0, hbt0]
      exact ⟨isPrimeProd_one ∅, one_dvd _⟩
    · simp only [fam, h0, ↓reduceIte, Finset.notMem_empty] at hm
  · intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by intro h; exact hij (Fin.ext (by omega))
      simp only [fam, hi, hj, ↓reduceIte, Finset.disjoint_empty_right]
    · simp only [fam, hi, ↓reduceIte, Finset.disjoint_empty_left]
  · intro i
    have hget := tableGet_tableAddAt tableZero_shapeOk (idx := 0) (j := i.val)
      (by omega) i.isLt SCALE
    rw [tableGet_tableZero i.isLt] at hget
    rw [hget]
    by_cases hi : i.val = 0
    · simp only [fam, hi, ↓reduceIte, Finset.sum_singleton, romanoffWeight_one, zero_add]
      norm_num [SCALE]
    · simp only [fam, hi, ↓reduceIte, Finset.sum_empty, Nat.cast_zero, zero_div, le_refl]

def TransInv (P : Finset ℕ) (p : ℕ) (bt _old cur : Table)
    (fam_old fam_cur : Fin 1024 → Finset ℕ) (used : Finset (Fin 1024)) : Prop :=
  ValidFamily (insert p P) bt cur fam_cur ∧
  (∀ k, ∀ x ∈ fam_cur k,
    x ∈ fam_old k ∨ ∃ s ∈ used, x ∈ (fam_old s).image (p * ·))

theorem applyTrans_ind {P : Finset ℕ} {p t : ℕ} {bt old : Table} {fam_old : Fin 1024 → Finset ℕ}
    (hold : ValidFamily P bt old fam_old)
    (hp : isGoodPrimeOrd p t = true) (hpnot : p ∉ P) :
    ∀ (tr : List (ℕ × ℕ)) (cur : Table) (fam_cur : Fin 1024 → Finset ℕ) (used : Finset (Fin 1024)),
      checkTrans bt t tr = true →
      (∀ s ∈ used, ∀ x ∈ tr.map Prod.fst, s.val < x) →
      TransInv P p bt old cur fam_old fam_cur used →
      ∃ fam_end, ValidFamily (insert p P) bt (applyTrans old (p - 2) cur tr) fam_end
  | [], cur, fam_cur, _, _, _, hinv => ⟨fam_cur, hinv.1⟩
  | (src, dst) :: rest, cur, fam_cur, used, hchk, hused_lt, hinv => by
    have ⟨hp2, ht0, hprime, hodd_p, hpdvd⟩ := isGoodPrimeOrd_sound hp
    simp only [checkTrans, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hinc, haux⟩
    simp only [checkTransAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at haux
    rcases haux with ⟨⟨⟨⟨hsrc_lt, hdst_lt⟩, hL_dvd_mod⟩, ht_dvd_mod⟩, haux_rest⟩
    have hL_dvd : tableGet bt src ∣ tableGet bt dst := Nat.dvd_of_mod_eq_zero hL_dvd_mod
    have ht_dvd : t ∣ tableGet bt dst := Nat.dvd_of_mod_eq_zero ht_dvd_mod
    let sFin : Fin 1024 := ⟨src, hsrc_lt⟩
    let dFin : Fin 1024 := ⟨dst, hdst_lt⟩
    let newImg : Finset ℕ := (fam_old sFin).image (p * ·)
    have hdisj_new : ∀ k : Fin 1024, Disjoint (fam_cur k) newImg := by
      intro k
      rw [Finset.disjoint_left]
      intro x hxk hxnew
      rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
      rcases hinv.2 k (p * m) hxk with hpm_old | ⟨s', hs'_used, hpm_img⟩
      · have hndvd := not_dvd_of_isPrimeProd hprime hpnot (hold.2.1 k (p * m) hpm_old).1
        exact hndvd (dvd_mul_right p m)
      · rcases Finset.mem_image.mp hpm_img with ⟨m', hm'_old, heq⟩
        have hmm' : m' = m := Nat.eq_of_mul_eq_mul_left hprime.pos heq
        subst hmm'
        have hs'_lt : s'.val < src := hused_lt s' hs'_used src (by simp)
        have hne : s' ≠ sFin := by intro h; rw [h] at hs'_lt; exact lt_irrefl src hs'_lt
        exact Finset.disjoint_left.mp (hold.2.2.1 s' sFin hne) hm'_old hm_old
    let fam_next : Fin 1024 → Finset ℕ := fun k =>
      if k = dFin then fam_cur dFin ∪ newImg else fam_cur k
    let addVal : ℕ := tableGet old src / (p - 2)
    let cur_next : Table := tableAddAt cur dst addVal
    have hcur_ok : tableShapeOk cur_next := tableAddAt_shapeOk hinv.1.1 dst addVal
    have hmem_ok : ∀ k, ∀ x ∈ fam_next k,
        IsPrimeProd (insert p P) x ∧ x ∣ 2 ^ (tableGet bt k.val) - 1 := by
      intro k x hx
      by_cases hk : k = dFin
      · subst hk
        simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · exact hinv.1.2.1 dFin x hxcur
        · rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
          have ⟨hm_pp, hm_dvd⟩ := hold.2.1 sFin m hm_old
          have hpp_pm := isPrimeProd_mul_prime hprime hodd_p hpnot hm_pp
          have hcop : Nat.Coprime p m :=
            hprime.coprime_iff_not_dvd.mpr (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
          have hp_dst : p ∣ 2 ^ (tableGet bt dst) - 1 :=
            dvd_trans hpdvd (dvd_two_pow_sub_one_of_dvd ht_dvd)
          have hm_dst : m ∣ 2 ^ (tableGet bt dst) - 1 :=
            dvd_trans hm_dvd (dvd_two_pow_sub_one_of_dvd hL_dvd)
          exact ⟨hpp_pm, hcop.mul_dvd_of_dvd_of_dvd hp_dst hm_dst⟩
      · simp only [fam_next, hk, ↓reduceIte] at hx
        exact hinv.1.2.1 k x hx
    have hdisj_next : ∀ i j, i ≠ j → Disjoint (fam_next i) (fam_next j) := by
      intro i j hij
      by_cases hi : i = dFin
      · subst hi
        have hj : j ≠ dFin := hij.symm
        simp only [fam_next, ↓reduceIte, hj]
        exact Finset.disjoint_union_left.mpr ⟨hinv.1.2.2.1 dFin j hij, (hdisj_new j).symm⟩
      · by_cases hj : j = dFin
        · subst hj
          simp only [fam_next, hi, ↓reduceIte]
          exact Finset.disjoint_union_right.mpr ⟨hinv.1.2.2.1 i dFin hij, hdisj_new i⟩
        · simp only [fam_next, hi, hj, ↓reduceIte]
          exact hinv.1.2.2.1 i j hij
    have hsum_next : ∀ k, ((tableGet cur_next k.val : ℚ) / (SCALE : ℚ)) ≤
        ∑ x ∈ fam_next k, romanoffWeight x := by
      intro k
      have hget := tableGet_tableAddAt hinv.1.1 (idx := dst) (j := k.val) hdst_lt k.isLt addVal
      change tableGet cur_next k.val = _ at hget
      rw [hget]
      by_cases hk : k = dFin
      · subst hk
        simp only [dFin, ↓reduceIte, fam_next]
        rw [Finset.sum_union (hdisj_new dFin)]
        have hcur_le := hinv.1.2.2.2 dFin
        have hinj : Set.InjOn (p * ·) (fam_old sFin : Set ℕ) :=
          fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hprime.pos heq
        have hsum_img : ∑ x ∈ newImg, romanoffWeight x =
            (∑ m ∈ fam_old sFin, romanoffWeight m) / ((p : ℚ) - 2) := by
          rw [Finset.sum_image hinj]
          have hcongr : ∑ m ∈ fam_old sFin, romanoffWeight (p * m) =
              ∑ m ∈ fam_old sFin, romanoffWeight m / ((p : ℚ) - 2) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hm_pp := (hold.2.1 sFin m hm).1
            exact romanoffWeight_mul_prime hprime hm_pp.1 (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
          rw [hcongr, ← Finset.sum_div]
        have hpm2_pos : (0 : ℚ) < (p : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 3 ≤ p)
          linarith
        have hpm2_cast : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
        have hadd_le : (addVal : ℚ) / (SCALE : ℚ) ≤ ∑ x ∈ newImg, romanoffWeight x := by
          rw [hsum_img]
          have hdiv1 : (addVal : ℚ) ≤ (tableGet old src : ℚ) / ((p : ℚ) - 2) := by
            rw [← hpm2_cast]
            exact nat_div_cast_le_div (tableGet old src) (p - 2)
          have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
          have hdiv2 : (addVal : ℚ) / (SCALE : ℚ) ≤
              ((tableGet old src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) := by
            rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
            exact div_le_div_of_nonneg_right hdiv1 (le_of_lt hsc_pos)
          have hdiv3 : ((tableGet old src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) ≤
              (∑ m ∈ fam_old sFin, romanoffWeight m) / ((p : ℚ) - 2) :=
            div_le_div_of_nonneg_right (hold.2.2.2 sFin) (le_of_lt hpm2_pos)
          exact le_trans hdiv2 hdiv3
        push_cast
        rw [add_div]
        exact add_le_add hcur_le hadd_le
      · have hkne : k.val ≠ dst := fun h => hk (Fin.ext h)
        simp only [hkne, hk, ↓reduceIte, fam_next]
        exact hinv.1.2.2.2 k
    have hinv_next : TransInv P p bt old cur_next fam_old fam_next (insert sFin used) := by
      refine ⟨⟨hcur_ok, hmem_ok, hdisj_next, hsum_next⟩, fun k x hx => ?_⟩
      by_cases hk : k = dFin
      · subst hk
        simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · rcases hinv.2 dFin x hxcur with h1 | ⟨s', hs', h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
        · exact Or.inr ⟨sFin, Finset.mem_insert_self sFin used, hxnew⟩
      · simp only [fam_next, hk, ↓reduceIte] at hx
        rcases hinv.2 k x hx with h1 | ⟨s', hs', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
    have hchk_rest : checkTrans bt t rest = true := by
      simp only [checkTrans, Bool.and_eq_true]
      exact ⟨isStrictlyInc_tail hinc, haux_rest⟩
    have hused_lt_next : ∀ s ∈ insert sFin used, ∀ x ∈ rest.map Prod.fst, s.val < x := by
      intro s hs x hx
      rcases Finset.mem_insert.mp hs with rfl | hs_old
      · exact isStrictlyInc_cons_lt hinc x hx
      · exact hused_lt s hs_old x (List.mem_cons_of_mem src hx)
    exact applyTrans_ind hold hp hpnot rest cur_next fam_next (insert sFin used)
      hchk_rest hused_lt_next hinv_next

theorem applyTrans_valid {P : Finset ℕ} {p t : ℕ} {bt st : Table} {tr : List (ℕ × ℕ)}
    (hst : ValidState P bt st) (hp : isGoodPrimeOrd p t = true) (hpnot : p ∉ P)
    (hchk : checkTrans bt t tr = true) :
    ValidState (insert p P) bt (applyTrans st (p - 2) st tr) := by
  rcases hst with ⟨fam, hfam⟩
  have hfam_ext : ValidFamily (insert p P) bt st fam :=
    ⟨hfam.1, fun i m hm => ⟨isPrimeProd_mono (Finset.subset_insert p P) (hfam.2.1 i m hm).1,
                            (hfam.2.1 i m hm).2⟩,
     hfam.2.2.1, hfam.2.2.2⟩
  have hinv0 : TransInv P p bt st st fam fam ∅ :=
    ⟨hfam_ext, fun _ _ hx => Or.inl hx⟩
  exact applyTrans_ind hfam hp hpnot tr st fam ∅ hchk (fun _ h => by simp at h) hinv0

theorem runChunk_valid {bt : Table} :
    ∀ (ch : List (ℕ × ℕ × List (ℕ × ℕ))) (P : Finset ℕ) (st : Table),
      ValidState P bt st →
      checkChunk bt ch = true →
      (ch.map Prod.fst).Nodup →
      (∀ p ∈ ch.map Prod.fst, p ∉ P) →
      ValidState (P ∪ (ch.map Prod.fst).toFinset) bt (runChunk bt st ch)
  | [], P, st, hst, _, _, _ => by simpa [runChunk] using hst
  | (p, t, tr) :: rest, P, st, hst, hchk, hnodup, hdisj => by
    simp only [checkChunk, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hgood, htr⟩, hrest⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hpnot : p ∉ P := hdisj p (by simp)
    have hst' := applyTrans_valid hst hgood hpnot htr
    have hdisj' : ∀ q ∈ rest.map Prod.fst, q ∉ insert p P := by
      intro q hq hmem
      rcases Finset.mem_insert.mp hmem with rfl | hqP
      · exact hnodup.1 hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hqP
    have hres := runChunk_valid rest (insert p P) _ hst' hrest hnodup.2 hdisj'
    have hset : insert p P ∪ (rest.map Prod.fst).toFinset =
        P ∪ (((p, t, tr) :: rest).map Prod.fst).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
      tauto
    rw [hset] at hres
    simpa [runChunk] using hres


theorem sumDivTable_le_sum_A {P : Finset ℕ} {bt st : Table} {fam : Fin 1024 → Finset ℕ}
    (hbt_pos : tableAllPos bt = true) (hfam : ValidFamily P bt st fam) :
    ∃ S_A : Finset ℕ,
      (∀ m ∈ S_A, IsPrimeProd P m) ∧
      ((sumDivTable bt st : ℚ) / (SCALE : ℚ)) ≤ ∑ m ∈ S_A, romanoffTerm m := by
  have ⟨hbt_ok, hbt_gt⟩ := tableAllPos_sound hbt_pos
  let rowSet : Fin 32 → Finset ℕ := fun r =>
    (Finset.univ : Finset (Fin 32)).biUnion (fun c => fam (rcIdx r c))
  let S_A : Finset ℕ := (Finset.univ : Finset (Fin 32)).biUnion rowSet
  refine ⟨S_A, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨r, _, hmr⟩
    rcases Finset.mem_biUnion.mp hmr with ⟨c, _, hmc⟩
    exact (hfam.2.1 (rcIdx r c) m hmc).1
  · rw [sumDivTable_eq_rc hbt_ok hfam.1]
    have hrow_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 32)) rowSet := by
      intro r₁ _ r₂ _ hne
      change Disjoint (rowSet r₁) (rowSet r₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨c₁, _, h1⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨c₂, _, h2⟩
      have hidx_ne : rcIdx r₁ c₁ ≠ rcIdx r₂ c₂ := fun h => hne (rcIdx_inj h).1
      exact Finset.disjoint_left.mp (hfam.2.2.1 _ _ hidx_ne) h1 h2
    rw [Finset.sum_biUnion hrow_disj]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro r _
    have hcol_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 32)) (fun c => fam (rcIdx r c)) := by
      intro c₁ _ c₂ _ hne
      have hidx_ne : rcIdx r c₁ ≠ rcIdx r c₂ := fun h => hne (rcIdx_inj h).2
      exact hfam.2.2.1 _ _ hidx_ne
    rw [Finset.sum_biUnion hcol_disj]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro c _
    let i := rcIdx r c
    have hL_pos : 0 < tableGet bt i.val := hbt_gt i.val i.isLt
    have hL_pos_q : (0 : ℚ) < (tableGet bt i.val : ℚ) := by exact_mod_cast hL_pos
    have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
    have h1 : ((tableGet st i.val / tableGet bt i.val : ℕ) : ℚ) / (SCALE : ℚ) ≤
        ((tableGet st i.val : ℚ) / (SCALE : ℚ)) / (tableGet bt i.val : ℚ) := by
      have hd := nat_div_cast_le_div (tableGet st i.val) (tableGet bt i.val)
      rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
      exact div_le_div_of_nonneg_right hd (le_of_lt hsc_pos)
    have h2 : ((tableGet st i.val : ℚ) / (SCALE : ℚ)) / (tableGet bt i.val : ℚ) ≤
        (∑ m ∈ fam i, romanoffWeight m) / (tableGet bt i.val : ℚ) :=
      div_le_div_of_nonneg_right (hfam.2.2.2 i) (le_of_lt hL_pos_q)
    have h3 : (∑ m ∈ fam i, romanoffWeight m) / (tableGet bt i.val : ℚ) ≤
        ∑ m ∈ fam i, romanoffTerm m := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro m hm
      have ⟨hm_pp, hm_dvd⟩ := hfam.2.1 i m hm
      exact romanoffTerm_ge_of_dvd hm_pp.2.1 hL_pos hm_dvd
    exact le_trans (le_trans h1 h2) h3

theorem gcdFuel_dvd_and_pos : ∀ (k a b : ℕ), 0 < a →
    0 < gcdFuel k a b ∧ gcdFuel k a b ∣ a ∧ gcdFuel k a b ∣ b
  | 0, _, _, _ => ⟨Nat.zero_lt_one, one_dvd _, one_dvd _⟩
  | k + 1, a, b, ha => by
    unfold gcdFuel
    by_cases hb : b == 0
    · have hb0 : b = 0 := by simpa using hb
      subst hb0
      simp [ha]
    · have hbne : b ≠ 0 := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ⟨hpos, hd_b, hd_m⟩ := gcdFuel_dvd_and_pos k b (a % b) (Nat.pos_of_ne_zero hbne)
      have hd_a : gcdFuel k b (a % b) ∣ a := by
        have hdiv := Nat.div_add_mod a b
        have h1 : gcdFuel k b (a % b) ∣ b * (a / b) := dvd_mul_of_dvd_left hd_b _
        have h2 : gcdFuel k b (a % b) ∣ b * (a / b) + a % b := dvd_add h1 hd_m
        rwa [hdiv] at h2
      exact ⟨hpos, hd_a, hd_b⟩

theorem lcmFast_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < lcmFast a b ∧ a ∣ lcmFast a b ∧ b ∣ lcmFast a b := by
  unfold lcmFast
  have ⟨hd_pos, hd_a, hd_b⟩ := gcdFuel_dvd_and_pos 24 a b ha
  rcases hd_a with ⟨ka, hka⟩
  rcases hd_b with ⟨kb, hkb⟩
  have hka_pos : 0 < ka := by
    by_contra h0; have : ka = 0 := by omega
    rw [this, mul_zero] at hka; omega
  have hkb_pos : 0 < kb := by
    by_contra h0; have : kb = 0 := by omega
    rw [this, mul_zero] at hkb; omega
  have hdiv_eq_a : a * b / gcdFuel 24 a b = a * kb := by
    have hmul : a * b = gcdFuel 24 a b * (a * kb) := by
      calc a * b = a * (gcdFuel 24 a b * kb) := by rw [← hkb]
        _ = gcdFuel 24 a b * (a * kb) := by ring
    rw [hmul, Nat.mul_div_right _ hd_pos]
  have hdiv_eq_b : a * b / gcdFuel 24 a b = ka * b := by
    have hmul : a * b = gcdFuel 24 a b * (ka * b) := by
      calc a * b = (gcdFuel 24 a b * ka) * b := by rw [← hka]
        _ = gcdFuel 24 a b * (ka * b) := by ring
    rw [hmul, Nat.mul_div_right _ hd_pos]
  refine ⟨by rw [hdiv_eq_a]; exact Nat.mul_pos ha hkb_pos,
          by rw [hdiv_eq_a]; exact dvd_mul_right a kb,
          by rw [hdiv_eq_b]; exact dvd_mul_left b ka⟩

theorem sumTopForOrd_append (l₁ l₂ : List (ℕ × ℕ)) (o : ℕ) :
    sumTopForOrd (l₁ ++ l₂) o = sumTopForOrd l₁ o + sumTopForOrd l₂ o := by
  induction l₁ with
  | nil => simp [sumTopForOrd]
  | cons x xs ih =>
    rcases x with ⟨L, w⟩
    simp only [List.cons_append, sumTopForOrd, ih]
    omega

theorem sumTopForOrd_eq_map_sum (idxs : List ℕ) (bt st : Table) (o : ℕ) :
    sumTopForOrd (idxs.map (fun i => (tableGet bt i, tableGet st i))) o =
      (idxs.map (fun i => tableGet st i / lcmFast (tableGet bt i) o)).sum := by
  induction idxs with
  | nil => rfl
  | cons idx rest ih =>
    simp only [List.map_cons, sumTopForOrd, List.sum_cons, ih]

theorem sumTopForOrd_le {P : Finset ℕ} {bt st : Table} {fam : Fin 1024 → Finset ℕ}
    (hbt_pos : tableAllPos bt = true) (hfam : ValidFamily P bt st fam)
    {q o : ℕ} (hq : isGoodPrimeOrd q o = true) (hqnot : q ∉ P) :
    ∀ (idxs : List ℕ),
      idxs.Nodup →
      idxs.all (fun i => i < 1024) = true →
      let top := idxs.map (fun i => (tableGet bt i, tableGet st i))
      ∃ S_q : Finset ℕ,
        (∀ m ∈ S_q, IsPrimeProd (insert q P) m ∧ q ∣ m) ∧
        ((sumTopForOrd top o / (q - 2) : ℕ) : ℚ) / (SCALE : ℚ) ≤ ∑ m ∈ S_q, romanoffTerm m := by
  have ⟨_, hbt_gt⟩ := tableAllPos_sound hbt_pos
  have ⟨hq2, ho0, hqprime, hqodd, hqdvd⟩ := isGoodPrimeOrd_sound hq
  intro idxs hnodup hlt top
  have haux : ∀ (l : List ℕ), l.Nodup → l.all (fun i => i < 1024) = true →
      ∃ S_l : Finset ℕ,
        (∀ x ∈ S_l, ∃ i ∈ l, ∃ h : i < 1024, x ∈ (fam ⟨i, h⟩).image (q * ·)) ∧
        (∀ x ∈ S_l, IsPrimeProd (insert q P) x ∧ q ∣ x) ∧
        (((l.map (fun i => tableGet st i / lcmFast (tableGet bt i) o)).sum : ℕ) : ℚ) /
          ((SCALE : ℚ) * ((q : ℚ) - 2)) ≤ ∑ x ∈ S_l, romanoffTerm x := by
    intro l
    induction l with
    | nil =>
      intro _ _
      exact ⟨∅, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩
    | cons idx rest ih =>
      intro hnd hall
      rw [List.nodup_cons] at hnd
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases ih hnd.2 hall.2 with ⟨S_r, hmem_r, hpp_r, hsum_r⟩
      let iFin : Fin 1024 := ⟨idx, hall.1⟩
      let img : Finset ℕ := (fam iFin).image (q * ·)
      have hdisj : Disjoint img S_r := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨m1, hm1, rfl⟩
        rcases hmem_r (q * m1) hx2 with ⟨idx2, hidx2_mem, hidx2_lt, hximg2⟩
        rcases Finset.mem_image.mp hximg2 with ⟨m2, hm2, heq⟩
        have hmm : m2 = m1 := Nat.eq_of_mul_eq_mul_left hqprime.pos heq
        subst hmm
        have hne : iFin ≠ ⟨idx2, hidx2_lt⟩ := by
          intro h
          have : idx = idx2 := congrArg Fin.val h
          subst this
          exact hnd.1 hidx2_mem
        exact Finset.disjoint_left.mp (hfam.2.2.1 iFin ⟨idx2, hidx2_lt⟩ hne) hm1 hm2
      refine ⟨img ∪ S_r, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact ⟨idx, by simp, hall.1, h1⟩
        · rcases hmem_r x h2 with ⟨j, hj, hjl, hxj⟩
          exact ⟨j, List.mem_cons_of_mem idx hj, hjl, hxj⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨m, hm, rfl⟩
          exact ⟨isPrimeProd_mul_prime hqprime hqodd hqnot (hfam.2.1 iFin m hm).1, dvd_mul_right q m⟩
        · exact hpp_r x h2
      · rw [Finset.sum_union hdisj, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        have hstep_img : ((tableGet st idx / lcmFast (tableGet bt idx) o : ℕ) : ℚ) /
            ((SCALE : ℚ) * ((q : ℚ) - 2)) ≤ ∑ x ∈ img, romanoffTerm x := by
          let L' := lcmFast (tableGet bt idx) o
          have hL_pos : 0 < tableGet bt idx := hbt_gt idx hall.1
          have ⟨hL'_pos, hL_dvd_L', ho_dvd_L'⟩ := lcmFast_spec hL_pos ho0
          have hL'_pos_q : (0 : ℚ) < (L' : ℚ) := by exact_mod_cast hL'_pos
          have hq2_pos : (0 : ℚ) < (q : ℚ) - 2 := by
            have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 3 ≤ q)
            linarith
          have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
          have hinj : Set.InjOn (q * ·) (fam iFin : Set ℕ) :=
            fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hqprime.pos heq
          have h1 : ((tableGet st idx / L' : ℕ) : ℚ) / ((SCALE : ℚ) * ((q : ℚ) - 2)) ≤
              ((tableGet st idx : ℚ) / (SCALE : ℚ)) / ((L' : ℚ) * ((q : ℚ) - 2)) := by
            have hd := nat_div_cast_le_div (tableGet st idx) L'
            have hden_pos : (0 : ℚ) < (SCALE : ℚ) * ((q : ℚ) - 2) := mul_pos hsc_pos hq2_pos
            have hstep := div_le_div_of_nonneg_right hd (le_of_lt hden_pos)
            have heq : (tableGet st idx : ℚ) / (L' : ℚ) / ((SCALE : ℚ) * ((q : ℚ) - 2)) =
                (tableGet st idx : ℚ) / (SCALE : ℚ) / ((L' : ℚ) * ((q : ℚ) - 2)) := by
              field_simp
            linarith
          have h2 : ((tableGet st idx : ℚ) / (SCALE : ℚ)) / ((L' : ℚ) * ((q : ℚ) - 2)) ≤
              (∑ m ∈ fam iFin, romanoffWeight m) / ((L' : ℚ) * ((q : ℚ) - 2)) :=
            div_le_div_of_nonneg_right (hfam.2.2.2 iFin) (le_of_lt (mul_pos hL'_pos_q hq2_pos))
          have h3 : (∑ m ∈ fam iFin, romanoffWeight m) / ((L' : ℚ) * ((q : ℚ) - 2)) ≤
              ∑ x ∈ img, romanoffTerm x := by
            rw [Finset.sum_image hinj, Finset.sum_div]
            apply Finset.sum_le_sum
            intro m hm
            have ⟨hm_pp, hm_dvd⟩ := hfam.2.1 iFin m hm
            have hndvd := not_dvd_of_isPrimeProd hqprime hqnot hm_pp
            have hcop : Nat.Coprime q m := hqprime.coprime_iff_not_dvd.mpr hndvd
            have hqm_dvd : q * m ∣ 2 ^ L' - 1 :=
              hcop.mul_dvd_of_dvd_of_dvd
                (dvd_trans hqdvd (dvd_two_pow_sub_one_of_dvd ho_dvd_L'))
                (dvd_trans hm_dvd (dvd_two_pow_sub_one_of_dvd hL_dvd_L'))
            have hterm := romanoffTerm_ge_of_dvd (hqodd.mul hm_pp.2.1) hL'_pos hqm_dvd
            rw [romanoffWeight_mul_prime hqprime hm_pp.1 hndvd] at hterm
            have heq : romanoffWeight m / ((L' : ℚ) * ((q : ℚ) - 2)) =
                romanoffWeight m / ((q : ℚ) - 2) / (L' : ℚ) := by
              field_simp
            linarith
          exact le_trans (le_trans h1 h2) h3
        exact add_le_add hstep_img hsum_r
  rcases haux idxs hnodup hlt with ⟨S_q, _, hpp_q, hsum_q⟩
  refine ⟨S_q, hpp_q, ?_⟩
  rw [sumTopForOrd_eq_map_sum]
  have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
  have hq2_cast : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hdiv := nat_div_cast_le_div
    (idxs.map (fun i => tableGet st i / lcmFast (tableGet bt i) o)).sum (q - 2)
  rw [hq2_cast] at hdiv
  have hstep := div_le_div_of_nonneg_right hdiv (le_of_lt hsc_pos)
  rw [div_div, mul_comm ((q : ℚ) - 2) (SCALE : ℚ)] at hstep
  exact le_trans hstep hsum_q

theorem evalBSlice_le {P : Finset ℕ} {bt st : Table} {fam : Fin 1024 → Finset ℕ}
    (hbt_pos : tableAllPos bt = true) (hfam : ValidFamily P bt st fam)
    {idxs : List ℕ} (hnodup_idx : idxs.Nodup) (hlt_idx : idxs.all (fun i => i < 1024) = true) :
    let top := idxs.map (fun i => (tableGet bt i, tableGet st i))
    ∀ (bs : List (ℕ × ℕ)),
      bs.all (fun po => isGoodPrimeOrd po.1 po.2) = true →
      (bs.map Prod.fst).Nodup →
      (∀ q ∈ bs.map Prod.fst, q ∉ P) →
      ∃ S_B : Finset ℕ,
        (∀ x ∈ S_B, 0 < x ∧ Odd x ∧ Squarefree x ∧ ∃ q ∈ bs.map Prod.fst, q ∣ x ∧ q ∉ P) ∧
        ((evalBSlice top bs : ℚ) / (SCALE : ℚ)) ≤ ∑ x ∈ S_B, romanoffTerm x := by
  intro top bs
  induction bs with
  | nil =>
    intro _ _ _
    exact ⟨∅, fun _ h => by simp at h, by simp [evalBSlice]⟩
  | cons qo rest ih =>
    rcases qo with ⟨q, o⟩
    intro hall hnd hdisjP
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [List.map_cons, List.nodup_cons] at hnd
    have hqnotP : q ∉ P := hdisjP q (by simp)
    have hdisjP_r : ∀ r ∈ rest.map Prod.fst, r ∉ P :=
      fun r hr => hdisjP r (List.mem_cons_of_mem q hr)
    rcases ih hall.2 hnd.2 hdisjP_r with ⟨S_r, hSr_prop, hSr_sum⟩
    rcases sumTopForOrd_le hbt_pos hfam hall.1 hqnotP idxs hnodup_idx hlt_idx with
      ⟨S_q, hSq_prop, hSq_sum⟩
    have hdisj_q_r : Disjoint S_q S_r := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hpp1 := (hSq_prop x hx1).1
      rcases (hSr_prop x hx2).2.2.2 with ⟨r, hr_mem, hr_dvd, hr_notP⟩
      have hr_prime : Nat.Prime r := by
        have hmem_rest : ∃ o', (r, o') ∈ rest := by
          rcases List.mem_map.mp hr_mem with ⟨⟨r', o'⟩, hm, heq⟩
          simp only at heq
          subst heq
          exact ⟨o', hm⟩
        rcases hmem_rest with ⟨o', hm⟩
        have hgood := List.all_eq_true.mp hall.2 (r, o') hm
        exact (isGoodPrimeOrd_sound hgood).2.2.1
      have hxne : x ≠ 0 := by have := hpp1.1; omega
      have hr_pf : r ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, hxne⟩
      have hr_in : r ∈ insert q P := hpp1.2.2.2 r hr_pf
      rcases Finset.mem_insert.mp hr_in with rfl | hrP
      · exact hnd.1 hr_mem
      · exact hr_notP hrP
    refine ⟨S_q ∪ S_r, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · have ⟨hpp, hqd⟩ := hSq_prop x h1
        exact ⟨hpp.1, hpp.2.1, hpp.2.2.1, q, by simp, hqd, hqnotP⟩
      · have ⟨h1, h2, h3, r, hrm, hrd, hrp⟩ := hSr_prop x h2
        exact ⟨h1, h2, h3, r, List.mem_cons_of_mem q hrm, hrd, hrp⟩
    · rw [Finset.sum_union hdisj_q_r]
      unfold evalBSlice
      push_cast
      rw [add_div]
      exact add_le_add hSq_sum hSr_sum

theorem disjoint_of_all_not_contains {l₁ l₂ : List ℕ}
    (h : l₂.all (fun q => !l₁.contains q) = true) : List.Disjoint l₁ l₂ := by
  intro x hx1 hx2
  have h1 := List.all_eq_true.mp h x hx2
  simp only [Bool.not_eq_true'] at h1
  have h2 : l₁.contains x = true := by simpa [List.contains_eq_mem] using hx1
  rw [h2] at h1
  contradiction

theorem evalBSlice_append (top : List (ℕ × ℕ)) : ∀ (l₁ l₂ : List (ℕ × ℕ)),
    evalBSlice top (l₁ ++ l₂) = evalBSlice top l₁ + evalBSlice top l₂
  | [], _ => by simp [evalBSlice]
  | (p, o) :: xs, l₂ => by
    simp only [List.cons_append, evalBSlice, evalBSlice_append top xs l₂]
    omega

theorem applyTrans_append (old : Table) (pm2 : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (cur : Table),
      applyTrans old pm2 cur (l₁ ++ l₂) = applyTrans old pm2 (applyTrans old pm2 cur l₁) l₂
  | [], _, _ => rfl
  | (_, _) :: xs, l₂, _ => applyTrans_append old pm2 xs l₂ _

theorem checkTransAux_append (bt : Table) (t : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)),
      checkTransAux bt t (l₁ ++ l₂) = (checkTransAux bt t l₁ && checkTransAux bt t l₂)
  | [], _ => by simp [checkTransAux]
  | (_, _) :: xs, l₂ => by
    simp only [List.cons_append, checkTransAux, checkTransAux_append bt t xs l₂, Bool.and_assoc]

theorem isStrictlyInc_append_of_lt : ∀ {l₁ l₂ : List ℕ} {a b : ℕ},
    isStrictlyInc (l₁ ++ [a]) = true → isStrictlyInc (b :: l₂) = true → a < b →
    isStrictlyInc ((l₁ ++ [a]) ++ (b :: l₂)) = true
  | [], l₂, a, b, _, h2, hab => by
    simp only [List.nil_append, List.singleton_append, isStrictlyInc, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hab, h2⟩
  | [x], l₂, a, b, h1, h2, hab => by
    simp only [List.cons_append, List.nil_append, isStrictlyInc, Bool.and_eq_true,
      decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, hab, h2⟩
  | x :: y :: rest, l₂, a, b, h1, h2, hab => by
    simp only [List.cons_append, isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    exact isStrictlyInc_append_of_lt (l₁ := y :: rest) (l₂ := l₂) h1.2 h2 hab

theorem getLast_append_right {α : Type} (l₁ l₂ : List α) (h : l₂ ≠ [])
    (h12 : l₁ ++ l₂ ≠ []) : (l₁ ++ l₂).getLast h12 = l₂.getLast h := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.getLast_cons (List.append_ne_nil_of_right_ne_nil as h)]
    exact ih _

theorem isStrictlyInc_append_getLast : ∀ {l₁ l₂ : List ℕ},
    (h1 : l₁ ≠ []) → (h2 : l₂ ≠ []) →
    isStrictlyInc l₁ = true → isStrictlyInc l₂ = true →
    l₁.getLast h1 < l₂.head h2 →
    isStrictlyInc (l₁ ++ l₂) = true := by
  intro l₁ l₂ h1 h2 hi1 hi2 hlt
  rcases List.exists_cons_of_ne_nil h2 with ⟨b, bs, rfl⟩
  have hlast : l₁ = l₁.dropLast ++ [l₁.getLast h1] := (List.dropLast_append_getLast h1).symm
  rw [hlast] at hi1 ⊢
  exact isStrictlyInc_append_of_lt hi1 hi2 hlt

theorem isStrictlyInc_append_opt {l₁ l₂ : List ℕ} {a b : ℕ}
    (hi1 : isStrictlyInc l₁ = true) (hi2 : isStrictlyInc l₂ = true)
    (hl : l₁.getLast? = some a) (hh : l₂.head? = some b) (hab : a < b) :
    isStrictlyInc (l₁ ++ l₂) = true := by
  have h1 : l₁ ≠ [] := by intro h; simp [h] at hl
  have h2 : l₂ ≠ [] := by intro h; simp [h] at hh
  have ha : l₁.getLast h1 = a := by
    rw [List.getLast?_eq_some_getLast h1] at hl; exact Option.some.inj hl
  have hb : l₂.head h2 = b := by
    cases l₂ with
    | nil => contradiction
    | cons x xs => simp at hh ⊢; exact hh
  exact isStrictlyInc_append_getLast h1 h2 hi1 hi2 (by rw [ha, hb]; exact hab)

theorem map_append_getLast?_some {α β : Type} (f : α → β) (l₁ l₂ : List α) {a : β}
    (h : (l₂.map f).getLast? = some a) : ((l₁ ++ l₂).map f).getLast? = some a := by
  rw [List.map_append]
  have hne : l₂.map f ≠ [] := by intro h0; simp [h0] at h
  rw [List.getLast?_append_of_ne_nil _ hne]
  exact h

theorem map_append_head?_some {α β : Type} (f : α → β) (l₁ l₂ : List α) {b : β}
    (h : (l₁.map f).head? = some b) : ((l₁ ++ l₂).map f).head? = some b := by
  rw [List.map_append]
  cases h1 : l₁.map f with
  | nil => simp [h1] at h
  | cons x xs => simp [h1] at h ⊢; exact h

theorem target_of_A_and_B {P : Finset ℕ} {bt st : Table} {idxs : List ℕ} {bs : List (ℕ × ℕ)}
    (hbt_pos : tableAllPos bt = true)
    (hst : ValidState P bt st)
    (hnodup_idx : idxs.Nodup)
    (hlt_idx : idxs.all (fun i => i < 1024) = true)
    (hbs_ok : bs.all (fun po => isGoodPrimeOrd po.1 po.2) = true)
    (hbs_nodup : (bs.map Prod.fst).Nodup)
    (hbs_disj : ∀ q ∈ bs.map Prod.fst, q ∉ P)
    (hgt : 193656 * (SCALE / 100000) <
      sumDivTable bt st +
      evalBSlice (idxs.map (fun i => (tableGet bt i, tableGet st i))) bs) :
    TargetStatement := by
  rcases hst with ⟨fam, hfam⟩
  rcases sumDivTable_le_sum_A hbt_pos hfam with ⟨S_A, hSA_pp, hSA_sum⟩
  rcases evalBSlice_le hbt_pos hfam hnodup_idx hlt_idx bs hbs_ok hbs_nodup hbs_disj with
    ⟨S_B, hSB_prop, hSB_sum⟩
  have hdisj_AB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hppA := hSA_pp x hxA
    rcases (hSB_prop x hxB).2.2.2 with ⟨q, hq_mem, hq_dvd, hq_notP⟩
    have hq_prime : Nat.Prime q := by
      rcases List.mem_map.mp hq_mem with ⟨⟨q', o'⟩, hm, heq⟩
      simp only at heq
      subst heq
      exact (isGoodPrimeOrd_sound (List.all_eq_true.mp hbs_ok (q', o') hm)).2.2.1
    exact not_dvd_of_isPrimeProd hq_prime hq_notP hppA hq_dvd
  refine ⟨S_A ∪ S_B, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · have hpp := hSA_pp m h1
      exact ⟨hpp.1, hpp.2.1, hpp.2.2.1⟩
    · have hp := hSB_prop m h2
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · rw [Finset.sum_union hdisj_AB]
    have htot := add_le_add hSA_sum hSB_sum
    have hstrict : (193656 : ℚ) / 100000 <
        ((sumDivTable bt st : ℚ) / (SCALE : ℚ)) +
        ((evalBSlice (idxs.map (fun i => (tableGet bt i, tableGet st i))) bs : ℚ) / (SCALE : ℚ)) := by
      rw [← add_div]
      have hgt_q : ((193656 * (SCALE / 100000) : ℕ) : ℚ) <
          ((sumDivTable bt st + evalBSlice (idxs.map (fun i => (tableGet bt i, tableGet st i))) bs : ℕ) : ℚ) := by
        exact_mod_cast hgt
      have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
      have hdiv := div_lt_div_of_pos_right hgt_q hsc_pos
      have hlhs : ((193656 * (SCALE / 100000) : ℕ) : ℚ) / (SCALE : ℚ) = (193656 : ℚ) / 100000 := by
        norm_num [SCALE]
      rw [hlhs] at hdiv
      simpa [Nat.cast_add] using hdiv
    exact lt_of_lt_of_le hstrict htot

end RomanoffR0Disproof
