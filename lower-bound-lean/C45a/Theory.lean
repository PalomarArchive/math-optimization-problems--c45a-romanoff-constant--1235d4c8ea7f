module

public import C45a.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Finset.Pairwise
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

namespace RomanoffC45aLB

/-! ### 1. List ordering, `Nodup`, and exact `gcd`/`lcm` helpers -/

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
    exact ⟨h1.1, isStrictlyInc_append_of_lt (l₁ := y :: rest) (l₂ := l₂) h1.2 h2 hab⟩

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
    | cons _ _ => simp at hh ⊢; exact hh
  exact isStrictlyInc_append_getLast h1 h2 hi1 hi2 (by rw [ha, hb]; exact hab)

theorem map_append_getLast?_some {α β : Type} (f : α → β) (l₁ l₂ : List α) {a : β}
    (h : (l₂.map f).getLast? = some a) : ((l₁ ++ l₂).map f).getLast? = some a := by
  rw [List.map_append]
  have hne : l₂.map f ≠ [] := by intro h0; simp [h0] at h
  rw [List.getLast?_append_of_ne_nil _ hne]
  exact h

theorem gcdExact_sound : ∀ (k a b d : ℕ), gcdExact k a b = some d → d = Nat.gcd a b
  | 0, _, _, _, h => by simp [gcdExact] at h
  | k + 1, a, b, d, h => by
    unfold gcdExact at h
    by_cases hb : b == 0
    · have hb0 : b = 0 := by simpa using hb
      subst hb0
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · have hbne : b ≠ 0 := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rw [gcdExact_sound k b (a % b) d h, Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]

theorem lcmExact_sound {a b L : ℕ} (hL : 0 < L) (h : lcmExact a b = L) :
    L = Nat.lcm a b := by
  unfold lcmExact at h
  cases hg : gcdExact 24 a b with
  | none => simp [hg] at h; omega
  | some g =>
    simp only [hg] at h
    by_cases hg0 : g == 0
    · simp [hg0] at h; omega
    · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h
      have heq : g = Nat.gcd a b := gcdExact_sound 24 a b g hg
      rw [← h, heq, Nat.lcm]

theorem gcd120_eq {L : ℕ} (h : 0 < gcd120 L) : gcd120 L = Nat.gcd L 120 := by
  unfold gcd120 at h ⊢
  cases hg : gcdExact 24 L 120 with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h ⊢
    exact gcdExact_sound 24 L 120 g hg

theorem gcdExact_pos_of_pos_right : ∀ {L : ℕ}, 0 < gcd120 L := by
  intro L
  have hstep2 : ∀ (k a b : ℕ), b < 2 ^ k → 0 < b →
      ∃ d, gcdExact (2 * k + 1) a b = some d ∧ 0 < d := by
    intro k
    induction k with
    | zero => intro _ b hb hpos; omega
    | succ k ih =>
      intro a b hb hpos
      have hbf : (b == 0) = false := by simp [Nat.ne_of_gt hpos]
      have h1 : gcdExact (2 * (k + 1) + 1) a b = gcdExact (2 * k + 2) b (a % b) := by
        change gcdExact ((2 * k + 2) + 1) a b = _
        conv_lhs => unfold gcdExact
        simp [hbf]
      by_cases hr : a % b = 0
      · refine ⟨b, ?_, hpos⟩
        rw [h1, hr]
        change gcdExact ((2 * k + 1) + 1) b 0 = some b
        conv_lhs => unfold gcdExact
        simp
      · have hr_pos : 0 < a % b := Nat.pos_of_ne_zero hr
        have hr_lt : a % b < b := Nat.mod_lt a hpos
        have hrf : (a % b == 0) = false := by simp [hr]
        have h2 : gcdExact (2 * k + 2) b (a % b) = gcdExact (2 * k + 1) (a % b) (b % (a % b)) := by
          change gcdExact ((2 * k + 1) + 1) b (a % b) = _
          conv_lhs => unfold gcdExact
          simp [hrf]
        have hr2_lt : b % (a % b) < 2 ^ k := by
          by_cases hhalf : a % b ≤ b / 2
          · have : b % (a % b) < a % b := Nat.mod_lt b hr_pos
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          · have hsub : b % (a % b) = b - a % b := by
              have hq : b / (a % b) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
              have hdm := Nat.div_add_mod b (a % b)
              rw [hq, mul_one] at hdm
              omega
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        by_cases hr2 : b % (a % b) = 0
        · refine ⟨a % b, ?_, hr_pos⟩
          rw [h1, h2, hr2]
          simp [gcdExact]
        · rcases ih (a % b) (b % (a % b)) hr2_lt (Nat.pos_of_ne_zero hr2) with ⟨d, hd, hdpos⟩
          exact ⟨d, by rw [h1, h2]; exact hd, hdpos⟩
  unfold gcd120
  have h120ne : (120 == 0) = false := by decide
  have hstep : gcdExact 24 L 120 = gcdExact 23 120 (L % 120) := by
    change gcdExact (23 + 1) L 120 = _
    conv_lhs => unfold gcdExact
    simp [h120ne]
  rw [hstep]
  by_cases hm : L % 120 = 0
  · rw [hm]; simp [gcdExact]
  · have hm_pos : 0 < L % 120 := Nat.pos_of_ne_zero hm
    have hm_lt : L % 120 < 2 ^ 11 := by
      have : L % 120 < 120 := Nat.mod_lt L (by decide)
      omega
    rcases hstep2 11 120 (L % 120) hm_lt hm_pos with ⟨d, hd, hdpos⟩
    rw [hd]
    exact hdpos

theorem gcd120_eq_nat_gcd (L : ℕ) : gcd120 L = Nat.gcd L 120 :=
  gcd120_eq gcdExact_pos_of_pos_right

/-! ### 2. Fast primality & exact multiplicative order soundness -/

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
  have hqsq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqle420 : q ≤ 420 := by
    by_contra hgt
    have : 421 * 421 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqne420 : q ≠ 420 := by
    intro heq; rw [heq] at hqp
    rcases hqp.eq_one_or_self_of_dvd 2 ⟨210, rfl⟩ with _ | _ <;> omega
  have hqmem : q ∈ smallPrimes := mem_smallPrimes_of_prime_lt_420 (by omega) hqp
  exact checkNoSmallDiv_sound smallPrimes_inc hchk q hqmem hqsq hqdvd

theorem powModAux_eq : ∀ (fuel base exp m acc : ℕ),
    exp < fuel → 1 < m → acc < m →
    powModAux fuel base exp m acc = (acc * base ^ exp) % m
  | 0, _, _, _, _, hlt, _, _ => by omega
  | fuel + 1, base, exp, m, acc, hlt, hm, hacc => by
    unfold powModAux
    by_cases h0 : exp == 0
    · have he0 : exp = 0 := by simpa using h0
      subst he0; simp [Nat.mod_eq_of_lt hacc]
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
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by rw [← sq, ← pow_mul]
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
  rw [powModAux_eq (e + 1) (a % m) e m 1 (by omega) hm (by omega), one_mul, ← Nat.pow_mod]

theorem zmod_two_pow_eq_one_iff {m e : ℕ} (hm : 1 < m) :
    (2 : ZMod m) ^ e = 1 ↔ powMod 2 e m = 1 := by
  rw [powMod_eq hm]
  constructor
  · intro h
    have hcast : ((2 ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    rwa [Nat.mod_eq_of_lt hm] at hcast
  · intro h
    have hcast : ((2 ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hm]
    simpa using hcast

theorem checkProperDivs_sound {p t : ℕ} : ∀ {n : ℕ},
    checkProperDivs p t n = true →
    ∀ d, 0 < d → d < n → d ∣ t → powMod 2 d p ≠ 1
  | 0, _, _, _, hlt, _ => by omega
  | n + 1, hchk, d, hd0, hlt, hdvd => by
    unfold checkProperDivs at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hdn : d = n
    · subst hdn
      have h1 : (d == 0) = false := by simp [Nat.ne_of_gt hd0]
      have h2 : (t % d != 0) = false := by
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      have h3 := hchk.1
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h3
      exact h3
    · exact checkProperDivs_sound hchk.2 d hd0 (by omega) hdvd

theorem isExactPrimeOrd_sound {p t : ℕ} (h : isExactPrimeOrd p t = true) :
    2 < p ∧ 0 < t ∧ Nat.Prime p ∧ Odd p ∧ orderOf (2 : ZMod p) = t := by
  simp only [isExactPrimeOrd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hp2, ht0⟩, hpr⟩, hpow⟩, hdivs⟩
  have hprime : Nat.Prime p := isPrimeFast_sound hpr
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have h1 : (2 : ZMod p) ^ t = 1 := (zmod_two_pow_eq_one_iff (by omega)).mpr hpow
  have hdvd : orderOf (2 : ZMod p) ∣ t := orderOf_dvd_of_pow_eq_one h1
  have hpos : 0 < orderOf (2 : ZMod p) := by
    by_contra h0
    have : orderOf (2 : ZMod p) = 0 := by omega
    rw [this, zero_dvd_iff] at hdvd; omega
  have hle : orderOf (2 : ZMod p) ≤ t := Nat.le_of_dvd ht0 hdvd
  have heq : orderOf (2 : ZMod p) = t := by
    by_contra hne
    have hlt : orderOf (2 : ZMod p) < t := by omega
    have hpm1 : powMod 2 (orderOf (2 : ZMod p)) p = 1 :=
      (zmod_two_pow_eq_one_iff (by omega)).mp (pow_orderOf_eq_one _)
    exact checkProperDivs_sound hdivs (orderOf (2 : ZMod p)) hpos hlt hdvd hpm1
  exact ⟨hp2, ht0, hprime, hodd, heq⟩

theorem isGoodPrimeOrd_sound {p t : ℕ} (h : isGoodPrimeOrd p t = true) :
    2 < p ∧ 0 < t ∧ Nat.Prime p ∧ Odd p ∧ (2 : ZMod p) ^ t = 1 := by
  simp only [isGoodPrimeOrd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hp2, ht0⟩, hpr⟩, hpow⟩
  have hprime : Nat.Prime p := isPrimeFast_sound hpr
  exact ⟨hp2, ht0, hprime, hprime.odd_of_ne_two (by omega),
         (zmod_two_pow_eq_one_iff (by omega)).mpr hpow⟩

/-- Exact multiplicative order on coprime products via `ZMod.chineseRemainder` + `Prod.orderOf`. -/
theorem orderOf_two_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    orderOf (2 : ZMod (a * b)) = Nat.lcm (orderOf (2 : ZMod a)) (orderOf (2 : ZMod b)) := by
  let e : ZMod (a * b) ≃* ZMod a × ZMod b := (ZMod.chineseRemainder hcop).toMulEquiv
  have hmap : e (2 : ZMod (a * b)) = ((2 : ZMod a), (2 : ZMod b)) := by
    change ZMod.chineseRemainder hcop (2 : ZMod (a * b)) = _
    exact map_ofNat (ZMod.chineseRemainder hcop) 2
  rw [← e.orderOf_eq (2 : ZMod (a * b)), hmap, Prod.orderOf_mk]

theorem orderOf_two_one : orderOf (2 : ZMod 1) = 1 :=
  orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)

theorem orderOf_two_pos_and_le_of_pow {m L : ℕ} (hL : 0 < L) (hpow : (2 : ZMod m) ^ L = 1) :
    0 < orderOf (2 : ZMod m) ∧ orderOf (2 : ZMod m) ≤ L := by
  have hdvd : orderOf (2 : ZMod m) ∣ L := orderOf_dvd_of_pow_eq_one hpow
  have hne0 : orderOf (2 : ZMod m) ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hdvd; omega
  exact ⟨Nat.pos_of_ne_zero hne0, Nat.le_of_dvd hL hdvd⟩

/-! ### 3. `romanoffWeight`, `romanoffTerm`, and floor/ceil division lemmas -/

theorem romanoffWeight_nonneg {m : ℕ} (hodd : Odd m) : 0 ≤ romanoffWeight m := by
  unfold romanoffWeight
  apply Finset.prod_nonneg
  intro p hp
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpne2 : p ≠ 2 := by
    intro h2; rw [h2] at hpdvd; rcases hodd with ⟨k, rfl⟩; omega
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hden : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  positivity

theorem romanoffWeight_one : romanoffWeight 1 = 1 := by simp [romanoffWeight]

theorem romanoffWeight_mul_prime {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hndvd : ¬ p ∣ m) :
    romanoffWeight (p * m) = romanoffWeight m / ((p : ℚ) - 2) := by
  unfold romanoffWeight
  have hpf : (p * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors, Finset.singleton_union]
  have hpnotmem : p ∉ m.primeFactors := fun hmem => hndvd (Nat.dvd_of_mem_primeFactors hmem)
  rw [hpf, Finset.prod_insert hpnotmem]; ring

theorem romanoffTerm_ge_of_pow {m L : ℕ} (hodd : Odd m) (hL : 0 < L)
    (hpow : (2 : ZMod m) ^ L = 1) :
    romanoffWeight m / (L : ℚ) ≤ romanoffTerm m := by
  unfold romanoffTerm
  have ⟨hord_pos, hord_le⟩ := orderOf_two_pos_and_le_of_pow hL hpow
  exact div_le_div_of_nonneg_left (romanoffWeight_nonneg hodd)
    (by exact_mod_cast hord_pos) (by exact_mod_cast hord_le)

theorem nat_div_cast_le_div (a b : ℕ) : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb)]
    exact_mod_cast Nat.div_mul_le_self a b

theorem div_le_nat_ceil_cast {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (((a + b - 1) / b : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmc : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    omega
  exact_mod_cast hle

/-! ### 4. 32x32 `Table` structural lemmas -/

theorem list_getD_eq_getElem {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem list_getD_mem {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [list_getD_eq_getElem l i d h]; exact List.getElem_mem h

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
  | _ :: _, 0, 0, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, _, _ => by simp [listAddAt]
  | _ :: _, _ + 1, 0, _, _, _ => by simp [listAddAt]
  | _ :: xs, c + 1, j + 1, d, hc, hj => by
    simp only [List.length_cons] at hc hj
    simp only [listAddAt, List.getD_cons_succ, Nat.succ.injEq]
    exact listAddAt_getD xs c j d (by omega) (by omega)

theorem tableZero_shapeOk : tableShapeOk tableZero := by
  refine ⟨by simp [tableZero], fun row hrow => ?_⟩
  simp only [tableZero, List.mem_replicate] at hrow
  rw [hrow.2]; simp

theorem tableGet_tableZero {idx : ℕ} (hidx : idx < 1024) : tableGet tableZero idx = 0 := by
  unfold tableGet tableZero
  rw [list_getD_eq_getElem _ (idx / 32) [] (by simp; omega), List.getElem_replicate]
  rw [list_getD_eq_getElem _ (idx % 32) 0 (by simp; omega), List.getElem_replicate]

theorem tableAddAtAux_shapeOk : ∀ (t : Table) (r c d : ℕ),
    (∀ row ∈ t, row.length = 32) →
    (tableAddAtAux t r c d).length = t.length ∧
    (∀ row ∈ tableAddAtAux t r c d, row.length = 32)
  | [], _, _, _, _ => ⟨rfl, fun _ h => by cases h⟩
  | row :: rows, 0, c, d, hlen => by
    refine ⟨rfl, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hmem
    · rw [listAddAt_length]; exact hlen row (by simp)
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
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, _, _, _ => by simp [tableAddAtAux]
  | _ :: _, _ + 1, 0, _, _, _, _ => by simp [tableAddAtAux]
  | _ :: rows, r + 1, r' + 1, c, d, hr, hr' => by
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
    have hrow_len : (t.getD (idx / 32) []).length = 32 := ht.2 _ (list_getD_mem t (idx / 32) [] hr1)
    rw [listAddAt_getD _ (idx % 32) (j % 32) d (by omega) (by omega)]
    have hiff : j % 32 = idx % 32 ↔ j = idx := by omega
    simp [hiff]
  · have hne : j ≠ idx := by omega
    simp [hreq, hne]

theorem tableAllPos_sound {t : Table} (h : tableAllPos t = true) :
    tableShapeOk t ∧ ∀ idx < 1024, 0 < tableGet t idx := by
  simp only [tableAllPos, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hrows⟩
  refine ⟨⟨hlen, fun row hrow => (hrows row hrow).1⟩, fun idx hidx => ?_⟩
  unfold tableGet
  have hr : idx / 32 < t.length := by rw [hlen]; omega
  have ⟨hrow_len, hrow_pos⟩ := hrows _ (list_getD_mem t (idx / 32) [] hr)
  exact hrow_pos _ (list_getD_mem _ (idx % 32) 0 (by rw [hrow_len]; omega))

def rcIdx (r c : Fin 32) : Fin 1024 :=
  ⟨32 * r.val + c.val, by have := r.isLt; have := c.isLt; omega⟩

theorem rcIdx_inj {r₁ c₁ r₂ c₂ : Fin 32} (h : rcIdx r₁ c₁ = rcIdx r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : 32 * r₁.val + c₁.val = 32 * r₂.val + c₂.val := congrArg Fin.val h
  have hc1 := c₁.isLt; have hc2 := c₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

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

theorem sumDivTable_eq_rc {bt st : Table} (hbt : tableShapeOk bt) (hst : tableShapeOk st) :
    sumDivTable bt st = ∑ r : Fin 32, ∑ c : Fin 32,
      tableGet st (rcIdx r c).val / tableGet bt (rcIdx r c).val := by
  rw [sumDivTable_aux bt st 32 hbt.1 hst.1 hbt.2 hst.2]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro c _
  have hr : (32 * r.val + c.val) / 32 = r.val := by have := c.isLt; omega
  have hc : (32 * r.val + c.val) % 32 = c.val := by have := c.isLt; omega
  simp [tableGet, rcIdx, hr, hc]

theorem sumBgRow_eq_sum (g : ℕ) : ∀ (b s : List ℕ) (n : ℕ),
    b.length = n → s.length = n →
    sumBgRow g b s = ∑ c : Fin n,
      if gcd120 (b.getD c.val 0) == g then
        (s.getD c.val 0 * g + b.getD c.val 0 - 1) / b.getD c.val 0
      else 0
  | [], [], 0, _, _ => by simp [sumBgRow]
  | L :: Ls, w :: ws, n + 1, hb, hs => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hs
    rw [sumBgRow, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sumBgRow_eq_sum g Ls ws n hb hs]
  | [], _ :: _, _, hb, hs => by simp at hb hs; omega
  | _ :: _, [], _, hb, hs => by simp at hb hs; omega
  | [], [], _ + 1, hb, _ => by simp at hb
  | _ :: _, _ :: _, 0, hb, _ => by simp at hb

theorem sumBgTable_aux (g : ℕ) : ∀ (bs ss : Table) (m : ℕ),
    bs.length = m → ss.length = m →
    (∀ row ∈ bs, row.length = 32) → (∀ row ∈ ss, row.length = 32) →
    sumBgTable g bs ss = ∑ r : Fin m, ∑ c : Fin 32,
      if gcd120 ((bs.getD r.val []).getD c.val 0) == g then
        ((ss.getD r.val []).getD c.val 0 * g + (bs.getD r.val []).getD c.val 0 - 1) /
          (bs.getD r.val []).getD c.val 0
      else 0
  | [], [], 0, _, _, _, _ => by simp [sumBgTable]
  | b :: bs, s :: ss, m + 1, hb, hs, hbl, hsl => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hs
    rw [sumBgTable, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sumBgRow_eq_sum g b s 32 (hbl b (by simp)) (hsl s (by simp))]
    rw [sumBgTable_aux g bs ss m hb hs
      (fun r hr => hbl r (List.mem_cons_of_mem b hr))
      (fun r hr => hsl r (List.mem_cons_of_mem s hr))]
  | [], _ :: _, _, hb, hs, _, _ => by simp at hb hs; omega
  | _ :: _, [], _, hb, hs, _, _ => by simp at hb hs; omega
  | [], [], _ + 1, hb, _, _, _ => by simp at hb
  | _ :: _, _ :: _, 0, hb, _, _, _ => by simp at hb

theorem sumBgTable_eq_rc (g : ℕ) {bt st : Table} (hbt : tableShapeOk bt) (hst : tableShapeOk st) :
    sumBgTable g bt st = ∑ r : Fin 32, ∑ c : Fin 32,
      if gcd120 (tableGet bt (rcIdx r c).val) == g then
        (tableGet st (rcIdx r c).val * g + tableGet bt (rcIdx r c).val - 1) /
          tableGet bt (rcIdx r c).val
      else 0 := by
  rw [sumBgTable_aux g bt st 32 hbt.1 hst.1 hbt.2 hst.2]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro c _
  have hr : (32 * r.val + c.val) / 32 = r.val := by have := c.isLt; omega
  have hc : (32 * r.val + c.val) % 32 = c.val := by have := c.isLt; omega
  simp [tableGet, rcIdx, hr, hc]

/-! ### 5. Stage 1 Exact-Order Dual-Bound DP (`ValidFamily2`) & Stage 2 Extension -/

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
  exact hpnot (hm.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by have := hm.1; omega⟩))

theorem isPrimeProd_mul_prime {P : Finset ℕ} {p m : ℕ}
    (hp : Nat.Prime p) (hodd_p : Odd p) (hpnot : p ∉ P) (hm : IsPrimeProd P m) :
    IsPrimeProd (insert p P) (p * m) := by
  have hndvd : ¬ p ∣ m := not_dvd_of_isPrimeProd hp hpnot hm
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hsqf : Squarefree (p * m) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hm.2.2.1⟩
  refine ⟨Nat.mul_pos hp.pos hm.1, hodd_p.mul hm.2.1, hsqf, ?_⟩
  intro q hq
  rw [Nat.primeFactors_mul hp.ne_zero (by have := hm.1; omega), hp.primeFactors,
      Finset.singleton_union] at hq
  rcases Finset.mem_insert.mp hq with rfl | hqm
  · exact Finset.mem_insert_self q P
  · exact Finset.mem_insert_of_mem (hm.2.2.2 q hqm)

theorem coprime_L_MOD_of_not_ell {P : Finset ℕ} (hP : ∀ q ∈ P, q ∉ ellPrimes)
    {m : ℕ} (hm : IsPrimeProd P m) : Nat.Coprime m L_MOD := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let q := (Nat.gcd m L_MOD).minFac
  have hqp : Nat.Prime q := Nat.minFac_prime hne
  have hqdvd_g : q ∣ Nat.gcd m L_MOD := Nat.minFac_dvd _
  have hqm : q ∣ m := dvd_trans hqdvd_g (Nat.gcd_dvd_left m L_MOD)
  have hqL : q ∣ L_MOD := dvd_trans hqdvd_g (Nat.gcd_dvd_right m L_MOD)
  have hq_in_P : q ∈ P := hm.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hqp, hqm, by have := hm.1; omega⟩)
  have hL_eq : L_MOD = 3 * (5 * (7 * (11 * (13 * (17 * 31))))) := rfl
  rw [hL_eq] at hqL
  have hq_eq_of_prime : ∀ {r : ℕ}, Nat.Prime r → q ∣ r → q = r := fun hr hdvd =>
    (hr.eq_one_or_self_of_dvd q hdvd).resolve_left hqp.ne_one
  have hq_in_ell : q ∈ ellPrimes := by
    simp only [ellPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rcases hqp.dvd_mul.mp hqL with h | h
    · exact Or.inl (hq_eq_of_prime (by decide) h)
    · rcases hqp.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inl (hq_eq_of_prime (by decide) h))
      · rcases hqp.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl (hq_eq_of_prime (by decide) h)))
        · rcases hqp.dvd_mul.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hq_eq_of_prime (by decide) h))))
          · rcases hqp.dvd_mul.mp h with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq_eq_of_prime (by decide) h)))))
            · rcases hqp.dvd_mul.mp h with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq_eq_of_prime (by decide) h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hq_eq_of_prime (by decide) h))))))
  exact hP q hq_in_P hq_in_ell

theorem not_coprime_L_MOD_of_ell_dvd {p m : ℕ} (hp : p ∈ ellPrimes) (hdvd : p ∣ m) :
    ¬ Nat.Coprime m L_MOD := by
  intro hcop
  have hp_gt1 : 1 < p := by
    simp only [ellPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hp_L : p ∣ L_MOD := by
    simp only [ellPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpdvd_g : p ∣ Nat.gcd m L_MOD := Nat.dvd_gcd hdvd hp_L
  rw [hcop.gcd_eq_one] at hpdvd_g
  have := Nat.le_of_dvd (by decide) hpdvd_g
  omega

/-- Stage 1 invariant: exact `orderOf (2 : ZMod m) = bt[i]`, pairwise-disjoint buckets,
and BOTH lower bound `stLo` AND upper bound `stHi` on the EXACT SAME family `fam`! -/
def ValidFamily2 (P : Finset ℕ) (bt stLo stHi : Table) (fam : Fin 1024 → Finset ℕ) : Prop :=
  tableShapeOk stLo ∧ tableShapeOk stHi ∧
  (∀ i, ∀ m ∈ fam i, IsPrimeProd P m ∧ orderOf (2 : ZMod m) = tableGet bt i.val) ∧
  (∀ i j, i ≠ j → Disjoint (fam i) (fam j)) ∧
  (∀ i, ((tableGet stLo i.val : ℚ) / (SCALE : ℚ)) ≤ ∑ m ∈ fam i, romanoffWeight m) ∧
  (∀ i, ∑ m ∈ fam i, romanoffWeight m ≤ ((tableGet stHi i.val : ℚ) / (SCALE : ℚ)))

def ValidState2 (P : Finset ℕ) (bt stLo stHi : Table) : Prop :=
  ∃ fam, ValidFamily2 P bt stLo stHi fam

theorem initState_valid2 {bt : Table} (hbt0 : tableGet bt 0 = 1) :
    ValidState2 ∅ bt (tableAddAt tableZero 0 SCALE) (tableAddAt tableZero 0 SCALE) := by
  let fam : Fin 1024 → Finset ℕ := fun i => if i.val = 0 then {1} else ∅
  refine ⟨fam, tableAddAt_shapeOk tableZero_shapeOk 0 SCALE,
          tableAddAt_shapeOk tableZero_shapeOk 0 SCALE, ?_, ?_, ?_, ?_⟩
  · intro i m hm
    by_cases h0 : i.val = 0
    · simp only [fam, h0, ↓reduceIte, Finset.mem_singleton] at hm
      subst hm; rw [h0, hbt0]
      exact ⟨isPrimeProd_one ∅, orderOf_two_one⟩
    · simp only [fam, h0, ↓reduceIte, Finset.notMem_empty] at hm
  · intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
      simp only [fam, hi, hj, ↓reduceIte, Finset.disjoint_empty_right]
    · simp only [fam, hi, ↓reduceIte, Finset.disjoint_empty_left]
  · intro i
    have hget := tableGet_tableAddAt tableZero_shapeOk (idx := 0) (j := i.val) (by omega) i.isLt SCALE
    rw [tableGet_tableZero i.isLt] at hget; rw [hget]
    by_cases hi : i.val = 0
    · simp only [fam, hi, ↓reduceIte, Finset.sum_singleton, romanoffWeight_one, zero_add]
      norm_num [SCALE]
    · simp only [fam, hi, ↓reduceIte, Finset.sum_empty, Nat.cast_zero, zero_div, le_refl]
  · intro i
    have hget := tableGet_tableAddAt tableZero_shapeOk (idx := 0) (j := i.val) (by omega) i.isLt SCALE
    rw [tableGet_tableZero i.isLt] at hget; rw [hget]
    by_cases hi : i.val = 0
    · simp only [fam, hi, ↓reduceIte, Finset.sum_singleton, romanoffWeight_one, zero_add]
      norm_num [SCALE]
    · simp only [fam, hi, ↓reduceIte, Finset.sum_empty, Nat.cast_zero, zero_div, le_refl]

def TransInv2 (P : Finset ℕ) (p : ℕ) (bt curLo curHi : Table)
    (fam_old fam_cur : Fin 1024 → Finset ℕ) (used : Finset (Fin 1024)) : Prop :=
  ValidFamily2 (insert p P) bt curLo curHi fam_cur ∧
  (∀ k, ∀ x ∈ fam_cur k, x ∈ fam_old k ∨ ∃ s ∈ used, x ∈ (fam_old s).image (p * ·))

theorem applyTrans2_ind {P : Finset ℕ} {p t : ℕ} {bt oldLo oldHi : Table}
    {fam_old : Fin 1024 → Finset ℕ}
    (hbt_pos : tableAllPos bt = true)
    (hold : ValidFamily2 P bt oldLo oldHi fam_old)
    (hp : isExactPrimeOrd p t = true) (hpnot : p ∉ P) :
    ∀ (tr : List (ℕ × ℕ)) (curLo curHi : Table) (fam_cur : Fin 1024 → Finset ℕ)
      (used : Finset (Fin 1024)),
      checkTransExact bt t tr = true →
      (∀ s ∈ used, ∀ x ∈ tr.map Prod.fst, s.val < x) →
      TransInv2 P p bt curLo curHi fam_old fam_cur used →
      ∃ fam_end, ValidFamily2 (insert p P) bt
        (applyTransLo oldLo (p - 2) curLo tr)
        (applyTransHi oldHi (p - 2) curHi tr) fam_end
  | [], _, _, fam_cur, _, _, _, hinv => ⟨fam_cur, hinv.1⟩
  | (src, dst) :: rest, curLo, curHi, fam_cur, used, hchk, hused_lt, hinv => by
    have ⟨_, hbt_gt⟩ := tableAllPos_sound hbt_pos
    have ⟨hp2, _, hprime, hodd_p, hpord⟩ := isExactPrimeOrd_sound hp
    simp only [checkTransExact, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hinc, haux⟩
    simp only [checkTransExactAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at haux
    rcases haux with ⟨⟨⟨hsrc_lt, hdst_lt⟩, hlcm_eq⟩, haux_rest⟩
    have hdst_pos : 0 < tableGet bt dst := hbt_gt dst hdst_lt
    have hlcm : tableGet bt dst = Nat.lcm (tableGet bt src) t :=
      lcmExact_sound hdst_pos hlcm_eq
    let sFin : Fin 1024 := ⟨src, hsrc_lt⟩
    let dFin : Fin 1024 := ⟨dst, hdst_lt⟩
    let newImg : Finset ℕ := (fam_old sFin).image (p * ·)
    have hdisj_new : ∀ k : Fin 1024, Disjoint (fam_cur k) newImg := by
      intro k; rw [Finset.disjoint_left]; intro x hxk hxnew
      rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
      rcases hinv.2 k (p * m) hxk with hpm_old | ⟨s', hs'_used, hpm_img⟩
      · exact not_dvd_of_isPrimeProd hprime hpnot (hold.2.2.1 k (p * m) hpm_old).1 (dvd_mul_right p m)
      · rcases Finset.mem_image.mp hpm_img with ⟨m', hm'_old, heq⟩
        have hmm' : m' = m := Nat.eq_of_mul_eq_mul_left hprime.pos heq
        subst hmm'
        have hs'_lt : s'.val < src := hused_lt s' hs'_used src (by simp)
        have hne : s' ≠ sFin := fun h => by rw [h] at hs'_lt; exact lt_irrefl src hs'_lt
        exact Finset.disjoint_left.mp (hold.2.2.2.1 s' sFin hne) hm'_old hm_old
    let fam_next : Fin 1024 → Finset ℕ := fun k =>
      if k = dFin then fam_cur dFin ∪ newImg else fam_cur k
    let addLo : ℕ := tableGet oldLo src / (p - 2)
    let addHi : ℕ := (tableGet oldHi src + (p - 2) - 1) / (p - 2)
    let curLo_next : Table := tableAddAt curLo dst addLo
    let curHi_next : Table := tableAddAt curHi dst addHi
    have hmem_ok : ∀ k, ∀ x ∈ fam_next k,
        IsPrimeProd (insert p P) x ∧ orderOf (2 : ZMod x) = tableGet bt k.val := by
      intro k x hx
      by_cases hk : k = dFin
      · subst hk
        simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · exact hinv.1.2.2.1 dFin x hxcur
        · rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
          have ⟨hm_pp, hm_ord⟩ := hold.2.2.1 sFin m hm_old
          have hcop : Nat.Coprime p m :=
            hprime.coprime_iff_not_dvd.mpr (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
          refine ⟨isPrimeProd_mul_prime hprime hodd_p hpnot hm_pp, ?_⟩
          rw [orderOf_two_mul_coprime hcop, hpord, hm_ord, Nat.lcm_comm]
          exact hlcm.symm
      · simp only [fam_next, hk, ↓reduceIte] at hx
        exact hinv.1.2.2.1 k x hx
    have hdisj_next : ∀ i j, i ≠ j → Disjoint (fam_next i) (fam_next j) := by
      intro i j hij
      by_cases hi : i = dFin
      · subst hi; have hj : j ≠ dFin := hij.symm
        simp only [fam_next, ↓reduceIte, hj]
        exact Finset.disjoint_union_left.mpr ⟨hinv.1.2.2.2.1 dFin j hij, (hdisj_new j).symm⟩
      · by_cases hj : j = dFin
        · subst hj; simp only [fam_next, hi, ↓reduceIte]
          exact Finset.disjoint_union_right.mpr ⟨hinv.1.2.2.2.1 i dFin hij, hdisj_new i⟩
        · simp only [fam_next, hi, hj, ↓reduceIte]
          exact hinv.1.2.2.2.1 i j hij
    have hsum_img : ∑ x ∈ newImg, romanoffWeight x =
        (∑ m ∈ fam_old sFin, romanoffWeight m) / ((p : ℚ) - 2) := by
      have hinj : Set.InjOn (p * ·) (fam_old sFin : Set ℕ) :=
        fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hprime.pos heq
      rw [Finset.sum_image hinj]
      have hcongr : ∑ m ∈ fam_old sFin, romanoffWeight (p * m) =
          ∑ m ∈ fam_old sFin, romanoffWeight m / ((p : ℚ) - 2) := by
        apply Finset.sum_congr rfl; intro m hm
        have hm_pp := (hold.2.2.1 sFin m hm).1
        exact romanoffWeight_mul_prime hprime hm_pp.1 (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
      rw [hcongr, ← Finset.sum_div]
    have hpm2_pos : (0 : ℚ) < (p : ℚ) - 2 := by
      have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have hpm2_cast : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
    have hsumLo_next : ∀ k, ((tableGet curLo_next k.val : ℚ) / (SCALE : ℚ)) ≤
        ∑ x ∈ fam_next k, romanoffWeight x := by
      intro k
      have hget := tableGet_tableAddAt hinv.1.1 (idx := dst) (j := k.val) hdst_lt k.isLt addLo
      change tableGet curLo_next k.val = _ at hget; rw [hget]
      by_cases hk : k = dFin
      · subst hk; simp only [dFin, ↓reduceIte, fam_next]
        rw [Finset.sum_union (hdisj_new dFin)]
        have hadd_le : (addLo : ℚ) / (SCALE : ℚ) ≤ ∑ x ∈ newImg, romanoffWeight x := by
          rw [hsum_img]
          have h1 : (addLo : ℚ) ≤ (tableGet oldLo src : ℚ) / ((p : ℚ) - 2) := by
            rw [← hpm2_cast]; exact nat_div_cast_le_div (tableGet oldLo src) (p - 2)
          have h2 : (addLo : ℚ) / (SCALE : ℚ) ≤
              ((tableGet oldLo src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) := by
            rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
            exact div_le_div_of_nonneg_right h1 (le_of_lt hsc_pos)
          exact le_trans h2 (div_le_div_of_nonneg_right (hold.2.2.2.2.1 sFin) (le_of_lt hpm2_pos))
        push_cast; rw [add_div]
        exact add_le_add (hinv.1.2.2.2.2.1 dFin) hadd_le
      · have hkne : k.val ≠ dst := fun h => hk (Fin.ext h)
        simp only [hkne, hk, ↓reduceIte, fam_next]; exact hinv.1.2.2.2.2.1 k
    have hsumHi_next : ∀ k, ∑ x ∈ fam_next k, romanoffWeight x ≤
        ((tableGet curHi_next k.val : ℚ) / (SCALE : ℚ)) := by
      intro k
      have hget := tableGet_tableAddAt hinv.1.2.1 (idx := dst) (j := k.val) hdst_lt k.isLt addHi
      change tableGet curHi_next k.val = _ at hget; rw [hget]
      by_cases hk : k = dFin
      · subst hk; simp only [dFin, ↓reduceIte, fam_next]
        rw [Finset.sum_union (hdisj_new dFin)]
        have hadd_le : ∑ x ∈ newImg, romanoffWeight x ≤ (addHi : ℚ) / (SCALE : ℚ) := by
          rw [hsum_img]
          have h1 : (∑ m ∈ fam_old sFin, romanoffWeight m) / ((p : ℚ) - 2) ≤
              ((tableGet oldHi src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) :=
            div_le_div_of_nonneg_right (hold.2.2.2.2.2 sFin) (le_of_lt hpm2_pos)
          have h2 : ((tableGet oldHi src : ℚ) / ((p : ℚ) - 2)) ≤ (addHi : ℚ) := by
            rw [← hpm2_cast]
            exact div_le_nat_ceil_cast (by omega : 0 < p - 2)
          have h3 : ((tableGet oldHi src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) ≤
              (addHi : ℚ) / (SCALE : ℚ) := by
            rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
            exact div_le_div_of_nonneg_right h2 (le_of_lt hsc_pos)
          exact le_trans h1 h3
        push_cast; rw [add_div]
        exact add_le_add (hinv.1.2.2.2.2.2 dFin) hadd_le
      · have hkne : k.val ≠ dst := fun h => hk (Fin.ext h)
        simp only [hkne, hk, ↓reduceIte, fam_next]; exact hinv.1.2.2.2.2.2 k
    have hinv_next : TransInv2 P p bt curLo_next curHi_next fam_old fam_next (insert sFin used) := by
      refine ⟨⟨tableAddAt_shapeOk hinv.1.1 dst addLo, tableAddAt_shapeOk hinv.1.2.1 dst addHi,
               hmem_ok, hdisj_next, hsumLo_next, hsumHi_next⟩, fun k x hx => ?_⟩
      by_cases hk : k = dFin
      · subst hk; simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · rcases hinv.2 dFin x hxcur with h1 | ⟨s', hs', h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
        · exact Or.inr ⟨sFin, Finset.mem_insert_self sFin used, hxnew⟩
      · simp only [fam_next, hk, ↓reduceIte] at hx
        rcases hinv.2 k x hx with h1 | ⟨s', hs', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
    have hchk_rest : checkTransExact bt t rest = true := by
      simp only [checkTransExact, Bool.and_eq_true]
      exact ⟨isStrictlyInc_tail hinc, haux_rest⟩
    have hused_lt_next : ∀ s ∈ insert sFin used, ∀ x ∈ rest.map Prod.fst, s.val < x := by
      intro s hs x hx
      rcases Finset.mem_insert.mp hs with rfl | hs_old
      · exact isStrictlyInc_cons_lt hinc x hx
      · exact hused_lt s hs_old x (List.mem_cons_of_mem src hx)
    exact applyTrans2_ind hbt_pos hold hp hpnot rest curLo_next curHi_next fam_next
      (insert sFin used) hchk_rest hused_lt_next hinv_next

theorem applyTrans2_valid {P : Finset ℕ} {p t : ℕ} {bt stLo stHi : Table} {tr : List (ℕ × ℕ)}
    (hbt_pos : tableAllPos bt = true)
    (hst : ValidState2 P bt stLo stHi) (hp : isExactPrimeOrd p t = true) (hpnot : p ∉ P)
    (hchk : checkTransExact bt t tr = true) :
    ValidState2 (insert p P) bt (applyTransLo stLo (p - 2) stLo tr) (applyTransHi stHi (p - 2) stHi tr) := by
  rcases hst with ⟨fam, hfam⟩
  have hfam_ext : ValidFamily2 (insert p P) bt stLo stHi fam :=
    ⟨hfam.1, hfam.2.1,
     fun i m hm => ⟨isPrimeProd_mono (Finset.subset_insert p P) (hfam.2.2.1 i m hm).1,
                    (hfam.2.2.1 i m hm).2⟩,
     hfam.2.2.2.1, hfam.2.2.2.2.1, hfam.2.2.2.2.2⟩
  exact applyTrans2_ind hbt_pos hfam hp hpnot tr stLo stHi fam ∅ hchk (fun _ h => by simp at h)
    ⟨hfam_ext, fun _ _ hx => Or.inl hx⟩

theorem runChunk2_valid {bt : Table} (hbt_pos : tableAllPos bt = true) :
    ∀ (ch : List (ℕ × ℕ × List (ℕ × ℕ))) (P : Finset ℕ) (stLo stHi : Table),
      ValidState2 P bt stLo stHi →
      checkChunkExact bt ch = true →
      (ch.map Prod.fst).Nodup →
      (∀ p ∈ ch.map Prod.fst, p ∉ P) →
      ValidState2 (P ∪ (ch.map Prod.fst).toFinset) bt (runChunkLo bt stLo ch) (runChunkHi bt stHi ch) ∧
      (∀ p ∈ ch.map Prod.fst, p ∉ ellPrimes)
  | [], P, stLo, stHi, hst, _, _, _ => ⟨by simpa [runChunkLo, runChunkHi] using hst, fun _ h => by simp at h⟩
  | (p, t, tr) :: rest, P, stLo, stHi, hst, hchk, hnodup, hdisj => by
    simp only [checkChunkExact, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hgood, hnotell⟩, htr⟩, hrest⟩
    have hp_notell : p ∉ ellPrimes := by
      intro hm; simp [List.contains_eq_mem, hm] at hnotell
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hst' := applyTrans2_valid hbt_pos hst hgood (hdisj p (by simp)) htr
    have hdisj' : ∀ q ∈ rest.map Prod.fst, q ∉ insert p P := by
      intro q hq hmem
      rcases Finset.mem_insert.mp hmem with rfl | hqP
      · exact hnodup.1 hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hqP
    rcases runChunk2_valid hbt_pos rest (insert p P) _ _ hst' hrest hnodup.2 hdisj' with ⟨hres, hrest_ell⟩
    have hset : insert p P ∪ (rest.map Prod.fst).toFinset =
        P ∪ (((p, t, tr) :: rest).map Prod.fst).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]; tauto
    rw [hset] at hres
    refine ⟨by simpa [runChunkLo, runChunkHi] using hres, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp_notell
    · exact hrest_ell q hq'

/-! ### 6. Stage 2 Extension (`ELL` primes) preserving `S_cop ⊆ S_all` & `¬ Coprime` on `S_all \ S_cop` -/

def ValidFamilyS2 (P : Finset ℕ) (S_cop : Finset ℕ) (bt stLo : Table)
    (fam : Fin 1024 → Finset ℕ) : Prop :=
  tableShapeOk stLo ∧
  (∀ i, ∀ m ∈ fam i, IsPrimeProd P m ∧ (2 : ZMod m) ^ (tableGet bt i.val) = 1) ∧
  (∀ i, ∀ m ∈ fam i, m ∈ S_cop ∨ ∃ p ∈ ellPrimes, p ∣ m) ∧
  (∀ i j, i ≠ j → Disjoint (fam i) (fam j)) ∧
  (∀ i, ((tableGet stLo i.val : ℚ) / (SCALE : ℚ)) ≤ ∑ m ∈ fam i, romanoffWeight m)

def TransInvS2 (P : Finset ℕ) (S_cop : Finset ℕ) (p : ℕ) (bt curLo : Table)
    (fam_old fam_cur : Fin 1024 → Finset ℕ) (used : Finset (Fin 1024)) : Prop :=
  ValidFamilyS2 (insert p P) S_cop bt curLo fam_cur ∧
  (∀ k, ∀ x ∈ fam_cur k, x ∈ fam_old k ∨ ∃ s ∈ used, x ∈ (fam_old s).image (p * ·)) ∧
  (∀ k, fam_old k ⊆ fam_cur k)

theorem applyTransS2_ind {P S_cop : Finset ℕ} {p t : ℕ} {bt oldLo : Table}
    {fam_old : Fin 1024 → Finset ℕ}
    (hold : ValidFamilyS2 P S_cop bt oldLo fam_old)
    (hp : isGoodPrimeOrd p t = true) (hp_ell : p ∈ ellPrimes) (hpnot : p ∉ P) :
    ∀ (tr : List (ℕ × ℕ)) (curLo : Table) (fam_cur : Fin 1024 → Finset ℕ)
      (used : Finset (Fin 1024)),
      checkTransDiv bt t tr = true →
      (∀ s ∈ used, ∀ x ∈ tr.map Prod.fst, s.val < x) →
      TransInvS2 P S_cop p bt curLo fam_old fam_cur used →
      ∃ fam_end, ValidFamilyS2 (insert p P) S_cop bt (applyTransLo oldLo (p - 2) curLo tr) fam_end ∧
        (∀ k, fam_old k ⊆ fam_end k)
  | [], _, fam_cur, _, _, _, hinv => ⟨fam_cur, hinv.1, hinv.2.2⟩
  | (src, dst) :: rest, curLo, fam_cur, used, hchk, hused_lt, hinv => by
    have ⟨hp2, _, hprime, hodd_p, hppow⟩ := isGoodPrimeOrd_sound hp
    simp only [checkTransDiv, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hinc, haux⟩
    simp only [checkTransDivAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at haux
    rcases haux with ⟨⟨⟨⟨hsrc_lt, hdst_lt⟩, hL_mod⟩, ht_mod⟩, haux_rest⟩
    have hL_dvd : tableGet bt src ∣ tableGet bt dst := Nat.dvd_of_mod_eq_zero hL_mod
    have ht_dvd : t ∣ tableGet bt dst := Nat.dvd_of_mod_eq_zero ht_mod
    let sFin : Fin 1024 := ⟨src, hsrc_lt⟩
    let dFin : Fin 1024 := ⟨dst, hdst_lt⟩
    let newImg : Finset ℕ := (fam_old sFin).image (p * ·)
    have hdisj_new : ∀ k : Fin 1024, Disjoint (fam_cur k) newImg := by
      intro k; rw [Finset.disjoint_left]; intro x hxk hxnew
      rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
      rcases hinv.2.1 k (p * m) hxk with hpm_old | ⟨s', hs'_used, hpm_img⟩
      · exact not_dvd_of_isPrimeProd hprime hpnot (hold.2.1 k (p * m) hpm_old).1 (dvd_mul_right p m)
      · rcases Finset.mem_image.mp hpm_img with ⟨m', hm'_old, heq⟩
        have hmm' : m' = m := Nat.eq_of_mul_eq_mul_left hprime.pos heq
        subst hmm'
        have hs'_lt : s'.val < src := hused_lt s' hs'_used src (by simp)
        have hne : s' ≠ sFin := fun h => by rw [h] at hs'_lt; exact lt_irrefl src hs'_lt
        exact Finset.disjoint_left.mp (hold.2.2.2.1 s' sFin hne) hm'_old hm_old
    let fam_next : Fin 1024 → Finset ℕ := fun k =>
      if k = dFin then fam_cur dFin ∪ newImg else fam_cur k
    let addLo : ℕ := tableGet oldLo src / (p - 2)
    let curLo_next : Table := tableAddAt curLo dst addLo
    have hmem_ok : ∀ k, ∀ x ∈ fam_next k,
        IsPrimeProd (insert p P) x ∧ (2 : ZMod x) ^ (tableGet bt k.val) = 1 := by
      intro k x hx
      by_cases hk : k = dFin
      · subst hk; simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · exact hinv.1.2.1 dFin x hxcur
        · rcases Finset.mem_image.mp hxnew with ⟨m, hm_old, rfl⟩
          have ⟨hm_pp, hm_pow⟩ := hold.2.1 sFin m hm_old
          have hcop : Nat.Coprime p m :=
            hprime.coprime_iff_not_dvd.mpr (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
          refine ⟨isPrimeProd_mul_prime hprime hodd_p hpnot hm_pp, ?_⟩
          let e := ZMod.chineseRemainder hcop
          apply e.injective
          rw [map_pow, map_one]
          have h2 : e (2 : ZMod (p * m)) = ((2 : ZMod p), (2 : ZMod m)) := map_ofNat e 2
          rw [h2]
          apply Prod.ext
          · change (2 : ZMod p) ^ tableGet bt dst = 1
            rcases ht_dvd with ⟨c, hc⟩; rw [hc, pow_mul, hppow, one_pow]
          · change (2 : ZMod m) ^ tableGet bt dst = 1
            rcases hL_dvd with ⟨c, hc⟩; rw [hc, pow_mul, hm_pow, one_pow]
      · simp only [fam_next, hk, ↓reduceIte] at hx; exact hinv.1.2.1 k x hx
    have hcop_or_ell : ∀ k, ∀ x ∈ fam_next k, x ∈ S_cop ∨ ∃ q ∈ ellPrimes, q ∣ x := by
      intro k x hx
      by_cases hk : k = dFin
      · subst hk; simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · exact hinv.1.2.2.1 dFin x hxcur
        · rcases Finset.mem_image.mp hxnew with ⟨m, _, rfl⟩
          exact Or.inr ⟨p, hp_ell, dvd_mul_right p m⟩
      · simp only [fam_next, hk, ↓reduceIte] at hx; exact hinv.1.2.2.1 k x hx
    have hdisj_next : ∀ i j, i ≠ j → Disjoint (fam_next i) (fam_next j) := by
      intro i j hij
      by_cases hi : i = dFin
      · subst hi; have hj : j ≠ dFin := hij.symm
        simp only [fam_next, ↓reduceIte, hj]
        exact Finset.disjoint_union_left.mpr ⟨hinv.1.2.2.2.1 dFin j hij, (hdisj_new j).symm⟩
      · by_cases hj : j = dFin
        · subst hj; simp only [fam_next, hi, ↓reduceIte]
          exact Finset.disjoint_union_right.mpr ⟨hinv.1.2.2.2.1 i dFin hij, hdisj_new i⟩
        · simp only [fam_next, hi, hj, ↓reduceIte]; exact hinv.1.2.2.2.1 i j hij
    have hsum_next : ∀ k, ((tableGet curLo_next k.val : ℚ) / (SCALE : ℚ)) ≤
        ∑ x ∈ fam_next k, romanoffWeight x := by
      intro k
      have hget := tableGet_tableAddAt hinv.1.1 (idx := dst) (j := k.val) hdst_lt k.isLt addLo
      change tableGet curLo_next k.val = _ at hget; rw [hget]
      by_cases hk : k = dFin
      · subst hk; simp only [dFin, ↓reduceIte, fam_next]
        rw [Finset.sum_union (hdisj_new dFin)]
        have hinj : Set.InjOn (p * ·) (fam_old sFin : Set ℕ) :=
          fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hprime.pos heq
        have hsum_img : ∑ x ∈ newImg, romanoffWeight x =
            (∑ m ∈ fam_old sFin, romanoffWeight m) / ((p : ℚ) - 2) := by
          rw [Finset.sum_image hinj]
          have hcongr : ∑ m ∈ fam_old sFin, romanoffWeight (p * m) =
              ∑ m ∈ fam_old sFin, romanoffWeight m / ((p : ℚ) - 2) := by
            apply Finset.sum_congr rfl; intro m hm
            have hm_pp := (hold.2.1 sFin m hm).1
            exact romanoffWeight_mul_prime hprime hm_pp.1 (not_dvd_of_isPrimeProd hprime hpnot hm_pp)
          rw [hcongr, ← Finset.sum_div]
        have hpm2_pos : (0 : ℚ) < (p : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 3 ≤ p)
          linarith
        have hpm2_cast : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
        have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
        have hadd_le : (addLo : ℚ) / (SCALE : ℚ) ≤ ∑ x ∈ newImg, romanoffWeight x := by
          rw [hsum_img]
          have h1 : (addLo : ℚ) ≤ (tableGet oldLo src : ℚ) / ((p : ℚ) - 2) := by
            rw [← hpm2_cast]; exact nat_div_cast_le_div (tableGet oldLo src) (p - 2)
          have h2 : (addLo : ℚ) / (SCALE : ℚ) ≤
              ((tableGet oldLo src : ℚ) / (SCALE : ℚ)) / ((p : ℚ) - 2) := by
            rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
            exact div_le_div_of_nonneg_right h1 (le_of_lt hsc_pos)
          exact le_trans h2 (div_le_div_of_nonneg_right (hold.2.2.2.2 sFin) (le_of_lt hpm2_pos))
        push_cast; rw [add_div]
        exact add_le_add (hinv.1.2.2.2.2 dFin) hadd_le
      · have hkne : k.val ≠ dst := fun h => hk (Fin.ext h)
        simp only [hkne, hk, ↓reduceIte, fam_next]; exact hinv.1.2.2.2.2 k
    have hsub_next : ∀ k, fam_old k ⊆ fam_next k := by
      intro k x hx
      by_cases hk : k = dFin
      · subst hk; simp only [fam_next, ↓reduceIte, Finset.mem_union]
        exact Or.inl (hinv.2.2 dFin hx)
      · simp only [fam_next, hk, ↓reduceIte]; exact hinv.2.2 k hx
    have hinv_next : TransInvS2 P S_cop p bt curLo_next fam_old fam_next (insert sFin used) := by
      refine ⟨⟨tableAddAt_shapeOk hinv.1.1 dst addLo, hmem_ok, hcop_or_ell, hdisj_next, hsum_next⟩,
              fun k x hx => ?_, hsub_next⟩
      by_cases hk : k = dFin
      · subst hk; simp only [fam_next, ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxcur | hxnew
        · rcases hinv.2.1 dFin x hxcur with h1 | ⟨s', hs', h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
        · exact Or.inr ⟨sFin, Finset.mem_insert_self sFin used, hxnew⟩
      · simp only [fam_next, hk, ↓reduceIte] at hx
        rcases hinv.2.1 k x hx with h1 | ⟨s', hs', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨s', Finset.mem_insert_of_mem hs', h2⟩
    have hchk_rest : checkTransDiv bt t rest = true := by
      simp only [checkTransDiv, Bool.and_eq_true]
      exact ⟨isStrictlyInc_tail hinc, haux_rest⟩
    have hused_lt_next : ∀ s ∈ insert sFin used, ∀ x ∈ rest.map Prod.fst, s.val < x := by
      intro s hs x hx
      rcases Finset.mem_insert.mp hs with rfl | hs_old
      · exact isStrictlyInc_cons_lt hinc x hx
      · exact hused_lt s hs_old x (List.mem_cons_of_mem src hx)
    exact applyTransS2_ind hold hp hp_ell hpnot rest curLo_next fam_next
      (insert sFin used) hchk_rest hused_lt_next hinv_next

theorem runChunkS2_valid {bt : Table} {S_cop : Finset ℕ} :
    ∀ (ch : List (ℕ × ℕ × List (ℕ × ℕ))) (P : Finset ℕ) (stLo : Table)
      (fam : Fin 1024 → Finset ℕ),
      ValidFamilyS2 P S_cop bt stLo fam →
      checkChunkDiv bt ch = true →
      (ch.map Prod.fst).Nodup →
      (∀ p ∈ ch.map Prod.fst, p ∉ P) →
      ∃ fam_end, ValidFamilyS2 (P ∪ (ch.map Prod.fst).toFinset) S_cop bt (runChunkLo bt stLo ch) fam_end ∧
        (∀ k, fam k ⊆ fam_end k)
  | [], P, stLo, fam, hfam, _, _, _ => ⟨fam, by simpa [runChunkLo] using hfam, fun _ => Finset.Subset.refl _⟩
  | (p, t, tr) :: rest, P, stLo, fam, hfam, hchk, hnodup, hdisj => by
    simp only [checkChunkDiv, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hgood, hpell_b⟩, htr⟩, hrest⟩
    have hp_ell : p ∈ ellPrimes := by simpa [List.contains_eq_mem] using hpell_b
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hfam_ext : ValidFamilyS2 (insert p P) S_cop bt stLo fam :=
      ⟨hfam.1, fun i m hm => ⟨isPrimeProd_mono (Finset.subset_insert p P) (hfam.2.1 i m hm).1,
                              (hfam.2.1 i m hm).2⟩,
       hfam.2.2.1, hfam.2.2.2.1, hfam.2.2.2.2⟩
    rcases applyTransS2_ind hfam hgood hp_ell (hdisj p (by simp)) tr stLo fam ∅ htr
      (fun _ h => by simp at h) ⟨hfam_ext, fun _ _ hx => Or.inl hx, fun _ => Finset.Subset.refl _⟩ with
      ⟨fam1, hfam1, hsub1⟩
    have hdisj' : ∀ q ∈ rest.map Prod.fst, q ∉ insert p P := by
      intro q hq hmem
      rcases Finset.mem_insert.mp hmem with rfl | hqP
      · exact hnodup.1 hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hqP
    rcases runChunkS2_valid rest (insert p P) _ fam1 hfam1 hrest hnodup.2 hdisj' with
      ⟨fam_end, hfam_end, hsub2⟩
    have hset : insert p P ∪ (rest.map Prod.fst).toFinset =
        P ∪ (((p, t, tr) :: rest).map Prod.fst).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]; tauto
    rw [hset] at hfam_end
    exact ⟨fam_end, by simpa [runChunkLo] using hfam_end, fun k => Finset.Subset.trans (hsub1 k) (hsub2 k)⟩

/-! ### 7. Extracting `S_cop ⊆ S_all`, exact `B_g` upper bounds, and `R0_lo` lower bound -/

def famUnion (fam : Fin 1024 → Finset ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin 32)).biUnion (fun r =>
    (Finset.univ : Finset (Fin 32)).biUnion (fun c => fam (rcIdx r c)))

theorem mem_famUnion_iff (fam : Fin 1024 → Finset ℕ) (m : ℕ) :
    m ∈ famUnion fam ↔ ∃ i : Fin 1024, m ∈ fam i := by
  unfold famUnion
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, c, h⟩; exact ⟨rcIdx r c, h⟩
  · rintro ⟨i, h⟩
    refine ⟨⟨i.val / 32, by have := i.isLt; omega⟩, ⟨i.val % 32, by omega⟩, ?_⟩
    convert h using 2
    ext; simp [rcIdx]; omega

theorem sum_famUnion {β : Type} [AddCommMonoid β] {fam : Fin 1024 → Finset ℕ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (fam i) (fam j)) (f : ℕ → β) :
    ∑ m ∈ famUnion fam, f m = ∑ r : Fin 32, ∑ c : Fin 32, ∑ m ∈ fam (rcIdx r c), f m := by
  unfold famUnion
  have hrow : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 32))
      (fun r => (Finset.univ : Finset (Fin 32)).biUnion (fun c => fam (rcIdx r c))) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨c₁, _, hx1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨c₂, _, hx2⟩
    exact Finset.disjoint_left.mp (hdisj _ _ (fun h => hne (rcIdx_inj h).1)) hx1 hx2
  rw [Finset.sum_biUnion hrow]
  apply Finset.sum_congr rfl; intro r _
  have hcol : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 32)) (fun c => fam (rcIdx r c)) := by
    intro c₁ _ c₂ _ hne
    exact hdisj _ _ (fun h => hne (rcIdx_inj h).2)
  exact Finset.sum_biUnion hcol

theorem stage1_stage2_extract {P1 : Finset ℕ} {bt stCopLo stCopHi stAllLo : Table}
    {chS2 : List (ℕ × ℕ × List (ℕ × ℕ))}
    (hbt_pos : tableAllPos bt = true)
    (hP1_ell : ∀ q ∈ P1, q ∉ ellPrimes)
    (hst1 : ValidState2 P1 bt stCopLo stCopHi)
    (hch2 : checkChunkDiv bt chS2 = true)
    (hnd2 : (chS2.map Prod.fst).Nodup)
    (hdisj2 : ∀ p ∈ chS2.map Prod.fst, p ∉ P1)
    (hst2_eq : runChunkLo bt stCopLo chS2 = stAllLo) :
    ∃ (S_cop S_all : Finset ℕ),
      S_cop ⊆ S_all ∧
      (∀ m ∈ S_all, 0 < m ∧ Odd m ∧ Squarefree m) ∧
      (∀ m ∈ S_cop, Nat.Coprime m L_MOD) ∧
      (∀ m ∈ S_all \ S_cop, ¬ Nat.Coprime m L_MOD) ∧
      (∀ i : Fin 16,
        ∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = div120 i),
          ((romanoffWeight m : ℝ) * (div120 i : ℝ) / (orderOf (2 : ZMod m) : ℝ)) ≤
          ((sumBgTable (div120 i) bt stCopHi : ℝ) / (SCALE : ℝ))) ∧
      (((sumDivTable bt stAllLo : ℝ) / (SCALE : ℝ)) ≤ ∑ m ∈ S_all, (romanoffTerm m : ℝ)) := by
  have ⟨hbt_ok, hbt_gt⟩ := tableAllPos_sound hbt_pos
  rcases hst1 with ⟨fam1, hfam1⟩
  let S_cop := famUnion fam1
  have hfam1_s2 : ValidFamilyS2 P1 S_cop bt stCopLo fam1 := by
    refine ⟨hfam1.1, fun i m hm => ?_, fun i m hm => Or.inl ((mem_famUnion_iff fam1 m).mpr ⟨i, hm⟩),
            hfam1.2.2.2.1, hfam1.2.2.2.2.1⟩
    have ⟨hpp, hord⟩ := hfam1.2.2.1 i m hm
    refine ⟨hpp, ?_⟩
    rw [← hord]; exact pow_orderOf_eq_one _
  rcases runChunkS2_valid chS2 P1 stCopLo fam1 hfam1_s2 hch2 hnd2 hdisj2 with ⟨fam2, hfam2, hsub⟩
  rw [hst2_eq] at hfam2
  let S_all := famUnion fam2
  refine ⟨S_cop, S_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases (mem_famUnion_iff fam1 m).mp hm with ⟨i, hi⟩
    exact (mem_famUnion_iff fam2 m).mpr ⟨i, hsub i hi⟩
  · intro m hm
    rcases (mem_famUnion_iff fam2 m).mp hm with ⟨i, hi⟩
    have hpp := (hfam2.2.1 i m hi).1
    exact ⟨hpp.1, hpp.2.1, hpp.2.2.1⟩
  · intro m hm
    rcases (mem_famUnion_iff fam1 m).mp hm with ⟨i, hi⟩
    exact coprime_L_MOD_of_not_ell hP1_ell (hfam1.2.2.1 i m hi).1
  · intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hm_all, hm_ncop⟩
    rcases (mem_famUnion_iff fam2 m).mp hm_all with ⟨i, hi⟩
    rcases hfam2.2.2.1 i m hi with h_in | ⟨p, hp_ell, hp_dvd⟩
    · exact absurd h_in hm_ncop
    · exact not_coprime_L_MOD_of_ell_dvd hp_ell hp_dvd
  · intro dIdx
    let g := div120 dIdx
    -- Work in ℚ first, then cast to ℝ!
    have hq : ∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = g),
        (romanoffWeight m * (g : ℚ) / (orderOf (2 : ZMod m) : ℚ)) ≤
        ((sumBgTable g bt stCopHi : ℚ) / (SCALE : ℚ)) := by
      rw [Finset.sum_filter, sum_famUnion hfam1.2.2.2.1]
      rw [sumBgTable_eq_rc g hbt_ok hfam1.2.1]
      push_cast; rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro r _
      rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro c _
      let idx := rcIdx r c
      let L := tableGet bt idx.val
      have hL_pos : 0 < L := hbt_gt idx.val idx.isLt
      have hL_pos_q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
      have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
      have hgcd_eq : gcd120 L = Nat.gcd L PER := gcd120_eq_nat_gcd L
      by_cases hg : Nat.gcd L PER = g
      · have hbeq : (gcd120 (tableGet bt (rcIdx r c).val) == g) = true := by
          change (gcd120 L == g) = true; rw [hgcd_eq, hg]; simp
        simp only [hbeq, ↓reduceIte]
        have hcongr : ∑ m ∈ fam1 idx,
            (if Nat.gcd (orderOf (2 : ZMod m)) PER = g then
              romanoffWeight m * (g : ℚ) / (orderOf (2 : ZMod m) : ℚ) else 0) =
            (∑ m ∈ fam1 idx, romanoffWeight m) * (g : ℚ) / (L : ℚ) := by
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl; intro m hm
          have hordL : orderOf (2 : ZMod m) = L := (hfam1.2.2.1 idx m hm).2
          rw [hordL]; split_ifs
          rfl
        rw [hcongr]
        have h1 : (∑ m ∈ fam1 idx, romanoffWeight m) * (g : ℚ) / (L : ℚ) ≤
            ((tableGet stCopHi idx.val : ℚ) / (SCALE : ℚ)) * (g : ℚ) / (L : ℚ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hL_pos_q)
          exact mul_le_mul_of_nonneg_right (hfam1.2.2.2.2.2 idx) (by positivity)
        have h2 : ((tableGet stCopHi idx.val : ℚ) / (SCALE : ℚ)) * (g : ℚ) / (L : ℚ) ≤
            (((tableGet stCopHi idx.val * g + L - 1) / L : ℕ) : ℚ) / (SCALE : ℚ) := by
          have hceil := div_le_nat_ceil_cast (a := tableGet stCopHi idx.val * g) hL_pos
          have hstep := div_le_div_of_nonneg_right hceil (le_of_lt hsc_pos)
          have hlhs : ((tableGet stCopHi idx.val * g : ℕ) : ℚ) / (L : ℚ) / (SCALE : ℚ) =
              ((tableGet stCopHi idx.val : ℚ) / (SCALE : ℚ)) * (g : ℚ) / (L : ℚ) := by
            push_cast; ring
          linarith
        exact le_trans h1 h2
      · have hbeq : (gcd120 (tableGet bt (rcIdx r c).val) == g) = false := by
          change (gcd120 L == g) = false; rw [hgcd_eq]; simp [hg]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_div]
        have hzero : ∑ m ∈ fam1 idx,
            (if Nat.gcd (orderOf (2 : ZMod m)) PER = g then
              romanoffWeight m * (g : ℚ) / (orderOf (2 : ZMod m) : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          have hordL : orderOf (2 : ZMod m) = L := (hfam1.2.2.1 idx m hm).2
          rw [hordL]; split_ifs
          rfl
        rw [hzero]
    have hr : ((∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = g),
        (romanoffWeight m * (g : ℚ) / (orderOf (2 : ZMod m) : ℚ)) : ℚ) : ℝ) ≤
        (((sumBgTable g bt stCopHi : ℚ) / (SCALE : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr
  · have hq : ((sumDivTable bt stAllLo : ℚ) / (SCALE : ℚ)) ≤ ∑ m ∈ S_all, romanoffTerm m := by
      rw [sumDivTable_eq_rc hbt_ok hfam2.1, sum_famUnion hfam2.2.2.2.1]
      push_cast; rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro r _
      rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro c _
      let idx := rcIdx r c
      let L := tableGet bt idx.val
      have hL_pos : 0 < L := hbt_gt idx.val idx.isLt
      have hL_pos_q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
      have hsc_pos : (0 : ℚ) < (SCALE : ℚ) := by norm_num [SCALE]
      have h1 : ((tableGet stAllLo idx.val / L : ℕ) : ℚ) / (SCALE : ℚ) ≤
          ((tableGet stAllLo idx.val : ℚ) / (SCALE : ℚ)) / (L : ℚ) := by
        have hd := nat_div_cast_le_div (tableGet stAllLo idx.val) L
        rw [div_div, mul_comm (SCALE : ℚ), ← div_div]
        exact div_le_div_of_nonneg_right hd (le_of_lt hsc_pos)
      have h2 : ((tableGet stAllLo idx.val : ℚ) / (SCALE : ℚ)) / (L : ℚ) ≤
          (∑ m ∈ fam2 idx, romanoffWeight m) / (L : ℚ) :=
        div_le_div_of_nonneg_right (hfam2.2.2.2.2 idx) (le_of_lt hL_pos_q)
      have h3 : (∑ m ∈ fam2 idx, romanoffWeight m) / (L : ℚ) ≤ ∑ m ∈ fam2 idx, romanoffTerm m := by
        rw [Finset.sum_div]
        apply Finset.sum_le_sum; intro m hm
        have ⟨hpp, hpow⟩ := hfam2.2.1 idx m hm
        exact romanoffTerm_ge_of_pow hpp.2.1 hL_pos hpow
      exact le_trans (le_trans h1 h2) h3
    have hr : ((((sumDivTable bt stAllLo : ℚ) / (SCALE : ℚ)) : ℚ) : ℝ) ≤
        ((∑ m ∈ S_all, romanoffTerm m : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hr

/-! ### 8. Helper lemma for micro-batched `applyTransLo`/`applyTransHi` & `checkTransExact` -/

theorem applyTransLo_append (old : Table) (pm2 : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (cur : Table),
      applyTransLo old pm2 cur (l₁ ++ l₂) = applyTransLo old pm2 (applyTransLo old pm2 cur l₁) l₂
  | [], _, _ => rfl
  | (_, _) :: xs, l₂, _ => applyTransLo_append old pm2 xs l₂ _

theorem applyTransHi_append (old : Table) (pm2 : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (cur : Table),
      applyTransHi old pm2 cur (l₁ ++ l₂) = applyTransHi old pm2 (applyTransHi old pm2 cur l₁) l₂
  | [], _, _ => rfl
  | (_, _) :: xs, l₂, _ => applyTransHi_append old pm2 xs l₂ _

theorem checkTransExactAux_append (bt : Table) (t : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)),
      checkTransExactAux bt t (l₁ ++ l₂) =
        (checkTransExactAux bt t l₁ && checkTransExactAux bt t l₂)
  | [], _ => by simp [checkTransExactAux]
  | (_, _) :: xs, l₂ => by
    simp only [List.cons_append, checkTransExactAux, checkTransExactAux_append bt t xs l₂,
               Bool.and_assoc]

theorem checkTransDivAux_append (bt : Table) (t : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)),
      checkTransDivAux bt t (l₁ ++ l₂) =
        (checkTransDivAux bt t l₁ && checkTransDivAux bt t l₂)
  | [], _ => by simp [checkTransDivAux]
  | (_, _) :: xs, l₂ => by
    simp only [List.cons_append, checkTransDivAux, checkTransDivAux_append bt t xs l₂,
               Bool.and_assoc]

theorem runChunkLo_append (bt st : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      runChunkLo bt st (l₁ ++ l₂) = runChunkLo bt (runChunkLo bt st l₁) l₂
  | [], _ => rfl
  | (_, _, _) :: xs, l₂ => runChunkLo_append bt _ xs l₂

theorem runChunkHi_append (bt st : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      runChunkHi bt st (l₁ ++ l₂) = runChunkHi bt (runChunkHi bt st l₁) l₂
  | [], _ => rfl
  | (_, _, _) :: xs, l₂ => runChunkHi_append bt _ xs l₂

theorem checkChunkExact_append (bt : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkChunkExact bt (l₁ ++ l₂) = (checkChunkExact bt l₁ && checkChunkExact bt l₂)
  | [], _ => by simp [checkChunkExact]
  | (_, _, _) :: xs, l₂ => by
    simp only [List.cons_append, checkChunkExact, checkChunkExact_append bt xs l₂, Bool.and_assoc]

end RomanoffC45aLB
