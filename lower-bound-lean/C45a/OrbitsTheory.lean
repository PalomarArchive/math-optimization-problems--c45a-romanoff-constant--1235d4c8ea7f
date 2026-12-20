module

public import C45a.Defs
public import C45a.Theory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace RomanoffC45aLB

/-! ### 1. Bit-level properties of `rotMask`, `primeMask`, `goodCountMask`, `sqSumMask` -/

theorem testBit_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (c : ℕ) :
    (a + b * 2 ^ k).testBit c = if c < k then a.testBit c else b.testBit (c - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hck
  · have hpow : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hck)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ c = a / 2 ^ c + b * 2 ^ (k - c) := by
      have heq : a + b * 2 ^ k = a + (b * 2 ^ (k - c)) * 2 ^ c := by rw [hpow]; ring
      rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
    have heven : 2 ∣ 2 ^ (k - c) := by
      have hpos : 1 ≤ k - c := by omega
      rw [← Nat.sub_add_cancel hpos, pow_succ]; exact dvd_mul_left 2 _
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq]
    have heq : a / 2 ^ c + b * (2 * q) = a / 2 ^ c + 2 * (b * q) := by ring
    rw [heq, Nat.add_mul_mod_self_left]
  · have hkc : k ≤ c := by omega
    have hpow : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by rw [← pow_add, Nat.add_sub_of_le hkc]
    have hdiv : (a + b * 2 ^ k) / 2 ^ c = b / 2 ^ (c - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

theorem lor_split30 (a b : ℕ) :
    (a % 2 ^ 30 ||| b % 2 ^ 30) + ((a / 2 ^ 30) ||| (b / 2 ^ 30)) * 2 ^ 30 = a ||| b := by
  apply Nat.eq_of_testBit_eq; intro c
  have hlt : (a % 2 ^ 30 ||| b % 2 ^ 30) < 2 ^ 30 :=
    Nat.or_lt_two_pow (Nat.mod_lt a (by positivity)) (Nat.mod_lt b (by positivity))
  rw [testBit_add_mul_two_pow hlt c]
  by_cases hc : c < 30
  · simp only [hc, ↓reduceIte, Nat.testBit_or, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
  · simp only [hc, ↓reduceIte, Nat.testBit_or, Nat.testBit_div_two_pow]
    have hadd : c - 30 + 30 = c := by omega
    rw [hadd]

theorem lor120_eq (a b : ℕ) : lor120 a b = a ||| b := by
  unfold lor120
  dsimp only
  have h1 : a / (2 ^ 30 * 2 ^ 30) = (a / 2 ^ 30) / 2 ^ 30 := by rw [Nat.div_div_eq_div_mul]
  have h2 : b / (2 ^ 30 * 2 ^ 30) = (b / 2 ^ 30) / 2 ^ 30 := by rw [Nat.div_div_eq_div_mul]
  have h3 : a / (2 ^ 30 * 2 ^ 30 * 2 ^ 30) = ((a / 2 ^ 30) / 2 ^ 30) / 2 ^ 30 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  have h4 : b / (2 ^ 30 * 2 ^ 30 * 2 ^ 30) = ((b / 2 ^ 30) / 2 ^ 30) / 2 ^ 30 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  rw [h1, h2, h3, h4, lor_split30, lor_split30, lor_split30]

theorem testBit_rotMask (s m c : ℕ) (hc : c < 120) :
    (rotMask s m).testBit c = m.testBit ((c + s) % 120) := by
  unfold rotMask POW2_120
  set m' := m % 2 ^ 120
  set s' := s % 120
  have hs'_lt : s' < 120 := Nat.mod_lt s (by decide)
  have hm'_lt : m' < 2 ^ 120 := Nat.mod_lt m (by positivity)
  have hm'_bit : ∀ x < 120, m'.testBit x = m.testBit x := fun x hx => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hx, Bool.true_and]
  by_cases hs0 : s' == 0
  · have h0 : s' = 0 := by simpa using hs0
    simp only [hs0, ↓reduceIte]
    have hmod : (c + s) % 120 = c := by
      have hs0' : s % 120 = 0 := h0
      rw [Nat.add_mod, hs0', add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hc]
    rw [hmod, hm'_bit c hc]
  · have hne0 : s' ≠ 0 := by simpa using hs0
    simp only [hs0, Bool.false_eq_true, ↓reduceIte]
    have hdiv_lt : m' / 2 ^ s' < 2 ^ (120 - s') := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (le_of_lt hs'_lt)]
      exact hm'_lt
    rw [testBit_add_mul_two_pow hdiv_lt c]
    by_cases hlt : c + s' < 120
    · have h1 : c < 120 - s' := by omega
      have h2 : s' + c < 120 := by omega
      have hmod : (c + s) % 120 = s' + c := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
        have : c + s' = s' + c := by omega
        change (c + s') % 120 = s' + c
        rw [this]; exact Nat.mod_eq_of_lt h2
      simp only [h1, ↓reduceIte, Nat.testBit_div_two_pow]
      rw [Nat.add_comm c s', hmod, hm'_bit (s' + c) h2]
    · have h1 : ¬ (c < 120 - s') := by omega
      have h3 : c - (120 - s') < s' := by omega
      have h3_120 : c - (120 - s') < 120 := by omega
      have hmod : (c + s) % 120 = c - (120 - s') := by
        have hsum : (c + s) % 120 = (c + s') % 120 := by
          rw [Nat.add_mod c s 120, Nat.add_mod c s' 120]
          change (c % 120 + s') % 120 = (c % 120 + s' % 120) % 120
          rw [Nat.mod_eq_of_lt hs'_lt]
        rw [hsum]
        have hsub : c + s' = 120 + (c - (120 - s')) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt h3_120]
      simp only [h1, ↓reduceIte, Nat.testBit_mod_two_pow, h3, decide_true, Bool.true_and]
      rw [hmod, hm'_bit _ h3_120]

theorem primeMaskPow2_le (o r : ℕ) : ∀ (k lo : ℕ), primeMaskPow2 o r lo k + 2 ^ lo ≤ 2 ^ (lo + 2 ^ k)
  | 0, lo => by
    unfold primeMaskPow2
    have hpow : 2 ^ (lo + 2 ^ 0) = 2 ^ lo + 2 ^ lo := by rw [pow_zero, pow_succ]; ring
    have h0 : 0 ≤ 2 ^ lo := Nat.zero_le _
    rw [hpow]; split_ifs <;> omega
  | k + 1, lo => by
    unfold primeMaskPow2
    have ha := primeMaskPow2_le o r k lo
    have hb := primeMaskPow2_le o r k (lo + 2 ^ k)
    have hpow : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow] at hb; omega

theorem primeMaskPow2_lt (o r : ℕ) (k lo : ℕ) : primeMaskPow2 o r lo k < 2 ^ (lo + 2 ^ k) := by
  have hle := primeMaskPow2_le o r k lo
  have hpos : 0 < 2 ^ lo := by positivity
  omega

theorem primeMaskPow2_dvd (o r : ℕ) : ∀ (k lo : ℕ), 2 ^ lo ∣ primeMaskPow2 o r lo k
  | 0, lo => by unfold primeMaskPow2; split_ifs; exact dvd_refl _; exact dvd_zero _
  | k + 1, lo => by
    unfold primeMaskPow2
    refine dvd_add (primeMaskPow2_dvd o r k lo) ?_
    exact dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right lo (2 ^ k))) (primeMaskPow2_dvd o r k (lo + 2 ^ k))

theorem testBit_primeMaskPow2 (o r : ℕ) : ∀ (k lo c : ℕ),
    (primeMaskPow2 o r lo k).testBit c = (decide (lo ≤ c ∧ c < lo + 2 ^ k ∧ c < 120) && (c % o == r))
  | 0, lo, c => by
    unfold primeMaskPow2
    by_cases h : (lo < 120 && (lo % o == r)) = true
    · simp only [h, ↓reduceIte, Nat.testBit_two_pow]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      by_cases hcl : c = lo
      · subst hcl; simp [h.1, h.2]
      · have hne : lo ≠ c := Ne.symm hcl
        have hnot : ¬ (lo ≤ c ∧ c < lo + 2 ^ 0 ∧ c < 120) := by omega
        simp only [hne, decide_false, hnot, Bool.false_and]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      symm; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      by_cases hcl : c = lo
      · subst hcl
        by_cases h120 : c < 120
        · right; intro heq; exact h (by simp [h120, heq])
        · left; omega
      · left; omega
  | k + 1, lo, c => by
    unfold primeMaskPow2
    have hlt := primeMaskPow2_lt o r k lo
    rcases primeMaskPow2_dvd o r k (lo + 2 ^ k) with ⟨q, hq⟩
    have hmul : primeMaskPow2 o r (lo + 2 ^ k) k = q * 2 ^ (lo + 2 ^ k) := by rw [hq, mul_comm]
    rw [hmul, testBit_add_mul_two_pow hlt c]
    have hq_bit : ∀ t, q.testBit t = (primeMaskPow2 o r (lo + 2 ^ k) k).testBit (t + (lo + 2 ^ k)) := by
      intro t
      have hdiv : (primeMaskPow2 o r (lo + 2 ^ k) k) / 2 ^ (lo + 2 ^ k) = q := by
        rw [hmul, Nat.mul_div_cancel _ (by positivity)]
      rw [← hdiv, Nat.testBit_div_two_pow]
    by_cases hc : c < lo + 2 ^ k
    · simp only [hc, ↓reduceIte, testBit_primeMaskPow2 o r k lo c]
      have hiff : (lo ≤ c ∧ c < lo + 2 ^ k ∧ c < 120) ↔ (lo ≤ c ∧ c < lo + 2 ^ (k + 1) ∧ c < 120) := by
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        omega
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; simpa [hc] using hiff)
    · simp only [hc, ↓reduceIte, hq_bit, testBit_primeMaskPow2 o r k (lo + 2 ^ k)]
      have hadd : c - (lo + 2 ^ k) + (lo + 2 ^ k) = c := by omega
      rw [hadd]
      have hpow : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]
      have hiff : (lo + 2 ^ k ≤ c ∧ c < lo + 2 ^ (k + 1) ∧ c < 120) ↔
          (lo ≤ c ∧ c < lo + 2 ^ (k + 1) ∧ c < 120) := by omega
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; simpa [hc] using hiff)

theorem testBit_primeMask (o r c : ℕ) (hc : c < 120) :
    (primeMask o r).testBit c = (c % o == r) := by
  unfold primeMask
  rw [testBit_primeMaskPow2]
  have h1 : 0 ≤ c ∧ c < 0 + 2 ^ 7 ∧ c < 120 := by omega
  rw [decide_eq_true h1, Bool.true_and]

/-! ### 2. Exact equivalence of `goodCountMask` / `sqSumMask` with `Fin 120` Finset counts -/

theorem forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

theorem range_split_eq (a b : ℕ) :
    Finset.range (a + b) = Finset.range a ∪ (Finset.range b).image (fun q => a + q) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    by_cases hxa : x < a
    · exact Or.inl hxa
    · exact Or.inr ⟨x - a, by omega, by omega⟩
  · rintro (h | ⟨q, hq, rfl⟩) <;> omega

theorem sub_one_mod_two_eq (m : ℕ) :
    Nat.sub 1 (Nat.mod m 2) = if m.testBit 0 = false then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
  change 1 - m % 2 = _
  have h := Nat.mod_lt m (by decide : 0 < 2)
  split_ifs with h0
  · simp only [decide_eq_false_iff_not] at h0; omega
  · simp only [decide_eq_false_iff_not, not_not] at h0; omega

theorem sumStrideAux_eq (g : ℕ) : ∀ (fuel n m : ℕ), 0 < fuel → n ≤ 2 ^ fuel →
    sumStrideAux (2 ^ g) fuel m n =
      ((Finset.range n).filter (fun q => m.testBit (q * g) = false)).card
  | 0, _, _, hpos, _ => by omega
  | fuel + 1, 0, _, _, _ => by simp [sumStrideAux]
  | fuel + 1, 1, m, _, _ => by
    change Nat.sub 1 (Nat.mod m 2) = _
    rw [sub_one_mod_two_eq, Finset.range_one]
    by_cases h : m.testBit 0 = false
    · simp only [h, ↓reduceIte]
      have hf : ({0} : Finset ℕ).filter (fun q => m.testBit (q * g) = false) = {0} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor; exact And.left; rintro rfl; simpa using h
      rw [hf, Finset.card_singleton]
    · have hf : ({0} : Finset ℕ).filter (fun q => m.testBit (q * g) = false) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hq⟩; exact h (by simpa using hq)
      rw [hf, Finset.card_empty]; simp [h]
  | fuel + 1, 2, m, _, _ => by
    change Nat.sub 1 (Nat.mod m 2) + Nat.sub 1 (Nat.mod (m / 2 ^ g) 2) = _
    rw [sub_one_mod_two_eq, sub_one_mod_two_eq, Nat.testBit_div_two_pow, zero_add]
    have h2 : Finset.range 2 = insert 0 ({1} : Finset ℕ) := by decide
    rw [h2, Finset.filter_insert]
    by_cases h0 : m.testBit 0 = false <;> by_cases h1 : m.testBit g = false <;>
      simp [h0, h1, Finset.filter_singleton]
  | fuel + 1, n + 3, m, _, hle => by
    have hf_pos : 0 < fuel := by
      by_contra h0
      have hf0 : fuel = 0 := by omega
      rw [hf0] at hle; norm_num at hle
    unfold sumStrideAux
    set q := Nat.div (n + 3) 2
    have hq_le : q ≤ 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      change (n + 3) / 2 ≤ 2 ^ fuel; omega
    have hr_le : Nat.sub (n + 3) q ≤ 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      change (n + 3) - (n + 3) / 2 ≤ 2 ^ fuel; omega
    have hsum_q : q + Nat.sub (n + 3) q = n + 3 := by
      change (n + 3) / 2 + ((n + 3) - (n + 3) / 2) = n + 3; omega
    change sumStrideAux (2 ^ g) fuel m q +
        sumStrideAux (2 ^ g) fuel (m / (2 ^ g) ^ q) (Nat.sub (n + 3) q) = _
    rw [sumStrideAux_eq g fuel q m hf_pos hq_le,
        sumStrideAux_eq g fuel (Nat.sub (n + 3) q) _ hf_pos hr_le]
    conv_rhs => rw [← hsum_q]
    rw [range_split_eq, Finset.filter_union, Finset.card_union_of_disjoint]
    · congr 1
      apply Finset.card_bij (fun j _ => q + j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
        refine ⟨⟨j, hj.1, rfl⟩, ?_⟩
        have hbit := hj.2
        rw [← pow_mul, Nat.testBit_div_two_pow] at hbit
        have heq : j * g + g * q = (q + j) * g := by ring
        rwa [heq] at hbit
      · intro j₁ _ j₂ _ heq; omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx.1 with ⟨j, hj, rfl⟩
        refine ⟨j, ⟨hj, ?_⟩, rfl⟩
        rw [← pow_mul, Nat.testBit_div_two_pow]
        have heq : j * g + g * q = (q + j) * g := by ring
        rw [heq]; exact hx.2
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2.1 with ⟨j, _, rfl⟩; omega

theorem sqDivAux_eq (g n : ℕ) : ∀ (fuel k m : ℕ), k ≤ 2 ^ fuel →
    sqDivAux (2 ^ g) n (fuel + 1) m k =
      ∑ r ∈ Finset.range k, (sumStrideAux (2 ^ g) 7 (m / 2 ^ r) n) ^ 2
  | 0, 0, _, _ => by simp [sqDivAux]
  | 0, 1, m, _ => by
    change forceNat (sumStrideAux (2 ^ g) 7 m n) (fun c => Nat.mul c c) = _
    simp [forceNat_eq, Finset.range_one, sq]
  | 0, k + 2, _, hle => by simp at hle
  | fuel + 1, 0, _, _ => by simp [sqDivAux]
  | fuel + 1, 1, m, _ => by
    change forceNat (sumStrideAux (2 ^ g) 7 m n) (fun c => Nat.mul c c) = _
    simp [forceNat_eq, Finset.range_one, sq]
  | fuel + 1, k + 2, m, hle => by
    unfold sqDivAux
    set h := Nat.div (k + 2) 2
    have hh_le : h ≤ 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      change (k + 2) / 2 ≤ 2 ^ fuel; omega
    have hr_le : Nat.sub (k + 2) h ≤ 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      change (k + 2) - (k + 2) / 2 ≤ 2 ^ fuel; omega
    have hsum_h : h + Nat.sub (k + 2) h = k + 2 := by
      change (k + 2) / 2 + ((k + 2) - (k + 2) / 2) = k + 2; omega
    change sqDivAux (2 ^ g) n (fuel + 1) m h +
        sqDivAux (2 ^ g) n (fuel + 1) (m / 2 ^ h) (Nat.sub (k + 2) h) = _
    rw [sqDivAux_eq g n fuel h m hh_le, sqDivAux_eq g n fuel (Nat.sub (k + 2) h) (m / 2 ^ h) hr_le]
    conv_rhs => rw [← hsum_h]
    rw [range_split_eq, Finset.sum_union]
    · congr 1
      apply Finset.sum_bij (fun d _ => h + d)
      · intro d hd; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
      · intro d₁ _ d₂ _ heq; omega
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩
      · intro d _
        rw [Nat.div_div_eq_div_mul, ← pow_add]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨d, _, rfl⟩; omega

theorem sumStrideAux_full_eq (m g n r : ℕ) (hg : 0 < g) (hr : r < g) (hgn : g * n = 120) :
    sumStrideAux (2 ^ g) 7 (m / 2 ^ r) n =
      ((Finset.univ : Finset (Fin 120)).filter (fun c => m.testBit c.val = false ∧ c.val % g = r)).card := by
  have hn_le : n ≤ 2 ^ 7 := by
    have : 1 * n ≤ g * n := Nat.mul_le_mul_right n hg
    omega
  rw [sumStrideAux_eq g 7 n (m / 2 ^ r) (by decide) hn_le]
  apply Finset.card_bij (fun q hq =>
    (⟨r + q * g, by
      have hqn : q < n := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      have hmul : (q + 1) * g ≤ n * g := Nat.mul_le_mul_right g hqn
      have hcomm : n * g = g * n := mul_comm n g
      have hexp : (q + 1) * g = q * g + g := by ring
      omega⟩ : Fin 120))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hbit := hq.2
    rw [Nat.testBit_div_two_pow, Nat.add_comm] at hbit
    exact ⟨hbit, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · intro q₁ _ q₂ _ h
    have hv : r + q₁ * g = r + q₂ * g := congrArg Fin.val h
    exact Nat.eq_of_mul_eq_mul_right hg (by omega)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq_eq : r + (c.val / g) * g = c.val := by
      have hdm := Nat.div_add_mod c.val g
      rw [hc.2] at hdm
      have hmul : (c.val / g) * g = g * (c.val / g) := mul_comm _ _
      omega
    have hq_lt : c.val / g < n := by
      rw [Nat.div_lt_iff_lt_mul hg]
      have hc120 : c.val < 120 := c.isLt
      have hcomm : n * g = g * n := mul_comm n g
      omega
    refine ⟨c.val / g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, ?_⟩, Fin.ext hq_eq⟩
    rw [Nat.testBit_div_two_pow, Nat.add_comm, hq_eq]; exact hc.1

theorem sqDivAux_eq_sum (m g n : ℕ) (hg : 0 < g) (hg64 : g ≤ 64) (hgn : g * n = 120) :
    sqDivAux (2 ^ g) n 7 m g =
      ∑ r ∈ Finset.range g,
        (((Finset.univ : Finset (Fin 120)).filter
          (fun c => m.testBit c.val = false ∧ c.val % g = r)).card) ^ 2 := by
  rw [sqDivAux_eq g n 6 g m (by omega)]
  apply Finset.sum_congr rfl; intro r hr
  rw [sumStrideAux_full_eq m g n r hg (Finset.mem_range.mp hr) hgn]

theorem goodCountMask_eq_card (m : ℕ) :
    goodCountMask m = ((Finset.univ : Finset (Fin 120)).filter (fun c => m.testBit c.val = false)).card := by
  unfold goodCountMask
  have h := sumStrideAux_full_eq m 1 120 0 (by decide) (by decide) (by decide)
  simp only [pow_one, pow_zero, Nat.div_one] at h
  rw [h]
  congr 1; ext c; simp [Nat.mod_one]

theorem dvd120_mem_listDivs120 (g : ℕ) (hgdvd : g ∣ 120) : g ∈ listDivs120 := by
  have hle : g ≤ 120 := Nat.le_of_dvd (by decide) hgdvd
  have hfin : ∀ x : Fin 121, x.val ∣ 120 → x.val ∈ listDivs120 := by decide
  exact hfin ⟨g, by omega⟩ hgdvd

theorem sqSumMask_eq_sum (m g : ℕ) (_hg : 0 < g) (hgdvd : g ∣ 120) :
    sqSumMask m g = ∑ r ∈ Finset.range g,
      (((Finset.univ : Finset (Fin 120)).filter
        (fun c => m.testBit c.val = false ∧ c.val % g = r)).card) ^ 2 := by
  have hmem := dvd120_mem_listDivs120 g hgdvd
  simp only [listDivs120, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [sqSumMask, forceNat_eq, Finset.range_one, Finset.sum_singleton]
    change goodCountMask m * goodCountMask m = _
    rw [← sq, goodCountMask_eq_card]
    congr 2; ext c; simp [Nat.mod_one]
  · exact sqDivAux_eq_sum m 2 60 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 3 40 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 4 30 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 5 24 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 6 20 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 8 15 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 10 12 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 12 10 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 15 8 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 20 6 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 24 5 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 30 4 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 40 3 (by decide) (by decide) (by decide)
  · exact sqDivAux_eq_sum m 60 2 (by decide) (by decide) (by decide)
  · simp only [sqSumMask, goodCountMask_eq_card]
    have hsum : ∑ r ∈ Finset.range 120,
        (((Finset.univ : Finset (Fin 120)).filter
          (fun c => m.testBit c.val = false ∧ c.val % 120 = r)).card) ^ 2 =
        ∑ r ∈ Finset.range 120,
          if m.testBit r = false then 1 else 0 := by
      apply Finset.sum_congr rfl; intro r hr
      have hrlt : r < 120 := Finset.mem_range.mp hr
      by_cases hbr : m.testBit r = false
      · have hfilt : (Finset.univ : Finset (Fin 120)).filter
            (fun c => m.testBit c.val = false ∧ c.val % 120 = r) = {⟨r, hrlt⟩} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Nat.mod_eq_of_lt c.isLt]
          constructor
          · rintro ⟨_, hcr⟩; exact Fin.ext hcr
          · rintro rfl; exact ⟨hbr, rfl⟩
        rw [hfilt, Finset.card_singleton]; simp [hbr]
      · have hfilt : (Finset.univ : Finset (Fin 120)).filter
            (fun c => m.testBit c.val = false ∧ c.val % 120 = r) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Nat.mod_eq_of_lt c.isLt]
          rintro ⟨hbc, hcr⟩; rw [hcr] at hbc; exact hbr hbc
        rw [hfilt, Finset.card_empty]; simp [hbr]
    rw [hsum, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun (r : ℕ) (hr : r ∈ (Finset.range 120).filter (fun r => m.testBit r = false)) =>
      (⟨r, Finset.mem_range.mp (Finset.mem_filter.mp hr).1⟩ : Fin 120))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact congrArg Fin.val h
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.isLt, hc⟩, by ext; rfl⟩
    · intro _ _; rfl

/-! ### 3. Exact cyclic shift invariance of `goodCountMask`, `sqSumMask`, and `statsOfMask` -/

theorem add_sub_mod_cancel {g : ℕ} (hg : 0 < g) (x s : ℕ) (hx : x < g) :
    ((x + s) + (g - s % g)) % g = x := by
  have hs := Nat.div_add_mod s g
  have hmod : s % g < g := Nat.mod_lt s hg
  have heq : (x + s) + (g - s % g) = x + g * (s / g + 1) := by
    have hmul : g * (s / g + 1) = g * (s / g) + g := by ring
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem add_inv_mod_cancel {g : ℕ} (hg : 0 < g) (y s : ℕ) (hy : y < g) :
    (((y + (g - s % g)) % g) + s) % g = y := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hs := Nat.div_add_mod s g
  have hmod : s % g < g := Nat.mod_lt s hg
  have heq : (y + (g - s % g)) + s = y + g * (s / g + 1) := by
    have hmul : g * (s / g + 1) = g * (s / g) + g := by ring
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem goodCountMask_rotMask (s m : ℕ) : goodCountMask (rotMask s m) = goodCountMask m := by
  rw [goodCountMask_eq_card, goodCountMask_eq_card]
  apply Finset.card_bij (fun (c : Fin 120) _ =>
    (⟨(c.val + s) % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rwa [testBit_rotMask s m c.val c.isLt] at hc
  · intro c₁ _ c₂ _ h
    have hv : (c₁.val + s) % 120 = (c₂.val + s) % 120 := congrArg Fin.val h
    have hsub : ((c₁.val + s) + (120 - s % 120)) % 120 = ((c₂.val + s) + (120 - s % 120)) % 120 := by
      rw [Nat.add_mod, hv, ← Nat.add_mod]
    rw [add_sub_mod_cancel (by decide) c₁.val s c₁.isLt,
        add_sub_mod_cancel (by decide) c₂.val s c₂.isLt] at hsub
    exact Fin.ext hsub
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let c : Fin 120 := ⟨(y.val + (120 - s % 120)) % 120, Nat.mod_lt _ (by decide)⟩
    have hcs : (c.val + s) % 120 = y.val := add_inv_mod_cancel (by decide) y.val s y.isLt
    refine ⟨c, ?_, Fin.ext hcs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [testBit_rotMask s m c.val c.isLt, hcs]; exact hy

theorem sqSumMask_rotMask (s m g : ℕ) (hg : 0 < g) (hgdvd : g ∣ 120) :
    sqSumMask (rotMask s m) g = sqSumMask m g := by
  rw [sqSumMask_eq_sum _ g hg hgdvd, sqSumMask_eq_sum _ g hg hgdvd]
  apply Finset.sum_bij (fun (r : ℕ) _ => (r + s) % g)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hg)
  · intro r₁ hr₁ r₂ hr₂ h
    have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂
    have hsub : ((r₁ + s) + (g - s % g)) % g = ((r₂ + s) + (g - s % g)) % g := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    rw [add_sub_mod_cancel hg r₁ s h1, add_sub_mod_cancel hg r₂ s h2] at hsub
    exact hsub
  · intro r' hr'
    have hr'lt := Finset.mem_range.mp hr'
    exact ⟨(r' + (g - s % g)) % g, Finset.mem_range.mpr (Nat.mod_lt _ hg),
           add_inv_mod_cancel hg r' s hr'lt⟩
  · intro r hr
    congr 1
    apply Finset.card_bij (fun (c : Fin 120) _ =>
      (⟨(c.val + s) % 120, Nat.mod_lt _ (by decide)⟩ : Fin 120))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hc1 := hc.1
      rw [testBit_rotMask s m c.val c.isLt] at hc1
      refine ⟨hc1, ?_⟩
      rw [Nat.mod_mod_of_dvd _ hgdvd, Nat.add_mod c.val s g, hc.2,
          Nat.add_mod r s g, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    · intro c₁ _ c₂ _ h
      have hv : (c₁.val + s) % 120 = (c₂.val + s) % 120 := congrArg Fin.val h
      have hsub : ((c₁.val + s) + (120 - s % 120)) % 120 = ((c₂.val + s) + (120 - s % 120)) % 120 := by
        rw [Nat.add_mod, hv, ← Nat.add_mod]
      rw [add_sub_mod_cancel (by decide) c₁.val s c₁.isLt,
          add_sub_mod_cancel (by decide) c₂.val s c₂.isLt] at hsub
      exact Fin.ext hsub
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let c : Fin 120 := ⟨(y.val + (120 - s % 120)) % 120, Nat.mod_lt _ (by decide)⟩
      have hcs : (c.val + s) % 120 = y.val := add_inv_mod_cancel (by decide) y.val s y.isLt
      refine ⟨c, ?_, Fin.ext hcs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [testBit_rotMask s m c.val c.isLt, hcs]; exact hy.1, ?_⟩
      have hrlt := Finset.mem_range.mp hr
      have hmod_g : (c.val + s) % g = (r + s) % g := by
        rw [← Nat.mod_mod_of_dvd (c.val + s) hgdvd, hcs, hy.2]
      have hsub : ((c.val % g + s) + (g - s % g)) % g = ((r + s) + (g - s % g)) % g := by
        have h1 : (c.val % g + s) % g = (c.val + s) % g := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod, h1, hmod_g, ← Nat.add_mod]
      rw [add_sub_mod_cancel hg (c.val % g) s (Nat.mod_lt _ hg), add_sub_mod_cancel hg r s hrlt] at hsub
      exact hsub

theorem statsOfMask_rotMask (bgList : List ℕ) (r0Tail s m : ℕ) :
    statsOfMask bgList r0Tail (rotMask s m) = statsOfMask bgList r0Tail m := by
  have h1 : goodCountMask (rotMask s m) = goodCountMask m := goodCountMask_rotMask s m
  have h2 : listDivs120.map (sqSumMask (rotMask s m)) = listDivs120.map (sqSumMask m) := by
    apply List.map_congr_left
    intro g hg
    have hg_spec : 0 < g ∧ g ∣ 120 := by
      simp only [listDivs120, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide⟩
    exact sqSumMask_rotMask s m g hg_spec.1 hg_spec.2
  simp only [statsOfMask, h1, h2]

theorem jOfMask_eq_stats (bgList : List ℕ) (r0Tail m : ℕ) :
    jOfMask bgList r0Tail m = (statsOfMask bgList r0Tail m).1 := rfl

theorem jOfMask_rotMask (bgList : List ℕ) (r0Tail s m : ℕ) :
    jOfMask bgList r0Tail (rotMask s m) = jOfMask bgList r0Tail m := by
  rw [jOfMask_eq_stats, jOfMask_eq_stats, statsOfMask_rotMask]

theorem jOfMask_ge_one (bgList : List ℕ) (r0Tail m : ℕ) : 1 ≤ jOfMask bgList r0Tail m := by
  unfold jOfMask statsOfMask jFromStats
  dsimp only
  split_ifs
  · exact le_refl 1
  · exact le_refl 1
  · exact Nat.le_add_right 1 _

/-! ### 4. Step-reduction soundness for 7-prime shift-merged orbit tables -/

def ShiftInvariant (F : ℕ → ℝ) : Prop :=
  ∀ s m, F (rotMask s m) = F m

def tableWeightedSum (wTab mTab : Table) (F : ℕ → ℝ) : ℝ :=
  ∑ r : Fin 32, ∑ c : Fin 32,
    (tableGet wTab (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val)

theorem tableWeightedSum_zero (mTab : Table) (F : ℕ → ℝ) :
    tableWeightedSum tableZero mTab F = 0 := by
  unfold tableWeightedSum
  apply Finset.sum_eq_zero; intro r _
  apply Finset.sum_eq_zero; intro c _
  rw [tableGet_tableZero (rcIdx r c).isLt]; simp

theorem tableWeightedSum_addAt {wTab mTab : Table} (hw : tableShapeOk wTab)
    {dst : ℕ} (hdst : dst < 1024) (d : ℕ) (F : ℕ → ℝ) :
    tableWeightedSum (tableAddAt wTab dst d) mTab F =
      tableWeightedSum wTab mTab F + (d : ℝ) * F (tableGet mTab dst) := by
  unfold tableWeightedSum
  let r0 : Fin 32 := ⟨dst / 32, by omega⟩
  let c0 : Fin 32 := ⟨dst % 32, by omega⟩
  have hrc0 : (rcIdx r0 c0).val = dst := by simp [rcIdx, r0, c0]; omega
  have hdiff : ∑ r : Fin 32, ∑ c : Fin 32,
      ((tableGet (tableAddAt wTab dst d) (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val) -
       (tableGet wTab (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val)) =
      (d : ℝ) * F (tableGet mTab dst) := by
    rw [Finset.sum_eq_single r0]
    · rw [Finset.sum_eq_single c0]
      · rw [tableGet_tableAddAt hw hdst (rcIdx r0 c0).isLt d, hrc0]
        simp only [↓reduceIte, Nat.cast_add]; ring
      · intro c _ hcne
        have hne : (rcIdx r0 c).val ≠ dst := by
          intro h; rw [← hrc0] at h
          exact hcne (rcIdx_inj (Fin.ext h)).2
        rw [tableGet_tableAddAt hw hdst (rcIdx r0 c).isLt d]; split_ifs with heq
        · exact absurd heq hne
        · ring
      · intro h; exact absurd (Finset.mem_univ c0) h
    · intro r _ hrne
      apply Finset.sum_eq_zero; intro c _
      have hne : (rcIdx r c).val ≠ dst := by
        intro h; rw [← hrc0] at h
        exact hrne (rcIdx_inj (Fin.ext h)).1
      rw [tableGet_tableAddAt hw hdst (rcIdx r c).isLt d]; split_ifs with heq
      · exact absurd heq hne
      · ring
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hsub : ∑ r : Fin 32, ∑ c : Fin 32,
      ((tableGet (tableAddAt wTab dst d) (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val) -
       (tableGet wTab (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val)) =
      (∑ r : Fin 32, ∑ c : Fin 32,
        (tableGet (tableAddAt wTab dst d) (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val)) -
      (∑ r : Fin 32, ∑ c : Fin 32,
        (tableGet wTab (rcIdx r c).val : ℝ) * F (tableGet mTab (rcIdx r c).val)) := by
    simp only [Finset.sum_sub_distrib]
  linarith

theorem accumTargetsAux_sum {F : ℕ → ℝ} (hF : ShiftInvariant F)
    (dstMasks : Table) (p o srcM srcW : ℕ) :
    ∀ (idx : ℕ) (acc : Table) (tgts : List (ℕ × ℕ)),
      tableShapeOk acc →
      checkTargetsAux dstMasks srcM o idx tgts = true →
      tableShapeOk (accumTargetsAux p o srcW idx acc tgts) ∧
      tableWeightedSum (accumTargetsAux p o srcW idx acc tgts) dstMasks F =
        tableWeightedSum acc dstMasks F +
        if idx = 0 then
          (srcW : ℝ) * (((p - o : ℕ) : ℝ) * F srcM + ∑ j : Fin o, F (srcM ||| primeMask o j.val))
        else
          (srcW : ℝ) * ∑ j ∈ (Finset.univ : Finset (Fin o)).filter (fun j => idx - 1 ≤ j.val),
            F (srcM ||| primeMask o j.val)
  | 0, acc, [], _, hchk => by simp [checkTargetsAux] at hchk
  | idx + 1, acc, [], hacc, hchk => by
    simp only [checkTargetsAux, beq_iff_eq] at hchk
    refine ⟨hacc, ?_⟩
    simp only [accumTargetsAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hempty : ((Finset.univ : Finset (Fin o)).filter (fun j => idx ≤ j.val)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := j.isLt; omega
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
  | 0, acc, (dst, sh) :: rest, hacc, hchk => by
    simp only [checkTargetsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hdst, hrot⟩, hrest⟩
    have hacc1 := tableAddAt_shapeOk hacc dst (srcW * (p - o))
    rcases accumTargetsAux_sum hF dstMasks p o srcM srcW 1 _ rest hacc1 hrest with ⟨hsh, hsum⟩
    refine ⟨hsh, ?_⟩
    simp only [accumTargetsAux, ↓reduceIte]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at hsum
    rw [hsum, tableWeightedSum_addAt hacc hdst _ F, ← hrot, hF sh srcM]
    have hall : (Finset.univ : Finset (Fin o)).filter (fun j => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hall]; push_cast; ring
  | idx + 1, acc, (dst, sh) :: rest, hacc, hchk => by
    simp only [checkTargetsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hdst, hrot⟩, hrest⟩
    have hacc1 := tableAddAt_shapeOk hacc dst srcW
    rcases accumTargetsAux_sum hF dstMasks p o srcM srcW (idx + 2) _ rest hacc1 hrest with ⟨hsh, hsum⟩
    refine ⟨hsh, ?_⟩
    simp only [accumTargetsAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at hsum
    have hsub2 : idx + 2 - 1 = idx + 1 := by omega
    rw [hsub2] at hsum
    rw [hsum, tableWeightedSum_addAt hacc hdst _ F, ← hrot, lor120_eq, hF sh (srcM ||| primeMask o idx)]
    have hidx_lt : idx < o := by
      have hlen : ∀ k (l : List (ℕ × ℕ)), checkTargetsAux dstMasks srcM o k l = true → k ≤ o + 1 := by
        intro k l; revert k
        induction l with
        | nil => intro k hk; cases k <;> simp [checkTargetsAux] at hk; omega
        | cons _ xs ih =>
          intro k hk
          cases k with
          | zero => omega
          | succ k' =>
            simp only [checkTargetsAux, Bool.and_eq_true] at hk
            have := ih (k' + 2) hk.2; omega
      have := hlen (idx + 2) rest hrest; omega
    let j0 : Fin o := ⟨idx, hidx_lt⟩
    have hsplit : (Finset.univ : Finset (Fin o)).filter (fun j => idx ≤ j.val) =
        insert j0 ((Finset.univ : Finset (Fin o)).filter (fun j => idx + 1 ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]
      omega
    have hj0not : j0 ∉ (Finset.univ : Finset (Fin o)).filter (fun j => idx + 1 ≤ j.val) := by
      simp [j0]
    rw [hsplit, Finset.sum_insert hj0not]
    ring

theorem accumOrbitStep_sum {F : ℕ → ℝ} (hF : ShiftInvariant F)
    (dstMasks : Table) (p o : ℕ) :
    ∀ (steps : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : Table),
      tableShapeOk acc →
      checkOrbitStep dstMasks o steps = true →
      tableShapeOk (accumOrbitStep p o acc steps) ∧
      tableWeightedSum (accumOrbitStep p o acc steps) dstMasks F =
        tableWeightedSum acc dstMasks F +
        (steps.map (fun st =>
          (st.2.1 : ℝ) * (((p - o : ℕ) : ℝ) * F st.1 + ∑ j : Fin o, F (st.1 ||| primeMask o j.val)))).sum
  | [], acc, hacc, _ => by simp [accumOrbitStep, hacc]
  | (srcM, srcW, tgts) :: rest, acc, hacc, hchk => by
    simp only [checkOrbitStep, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨_, htgts⟩, hrest⟩
    rcases accumTargetsAux_sum hF dstMasks p o srcM srcW 0 acc tgts hacc htgts with ⟨hacc1, hsum1⟩
    rcases accumOrbitStep_sum hF dstMasks p o rest _ hacc1 hrest with ⟨hsh, hsum2⟩
    refine ⟨hsh, ?_⟩
    simp only [accumOrbitStep, List.map_cons, List.sum_cons]
    rw [hsum2, hsum1]
    simp only [↓reduceIte]
    ring

/-! ### 5. Per-prime mask collapse for the 7 primes `[13, 11, 3, 17, 5, 7, 31]` -/

/-- For a prime `p` with order `o` of `2`, map residue `r < p` to `primeMask o idx`
if `r = 2^idx % p`, else `0`. -/
def findPowIdx (p r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | o + 1 => if powMod 2 o p == r then some o else findPowIdx p r o

def maskOfPrime (p o r : ℕ) : ℕ :=
  match findPowIdx p r o with
  | some idx => primeMask o idx
  | none => 0

theorem prime_collapse_gen {p o : ℕ} (F : ℕ → ℝ) (m : ℕ)
    (himg : ∃ f : Fin o → Fin p, Function.Injective f ∧
      (∀ idx : Fin o, maskOfPrime p o (f idx).val = primeMask o idx.val) ∧
      (∀ r : Fin p, (∀ idx : Fin o, r ≠ f idx) → maskOfPrime p o r.val = 0)) :
    ∑ r : Fin p, F (m ||| maskOfPrime p o r.val) =
      ((p - o : ℕ) : ℝ) * F m + ∑ idx : Fin o, F (m ||| primeMask o idx.val) := by
  rcases himg with ⟨f, hinj, hhit, hmiss⟩
  let S : Finset (Fin p) := Finset.univ.image f
  have hS_card : S.card = o := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : Sᶜ.card = p - o := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  rw [← Finset.sum_add_sum_compl S]
  have h1 : ∑ r ∈ S, F (m ||| maskOfPrime p o r.val) = ∑ idx : Fin o, F (m ||| primeMask o idx.val) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl; intro idx _
    rw [hhit idx]
  have h2 : ∑ r ∈ Sᶜ, F (m ||| maskOfPrime p o r.val) = ((p - o : ℕ) : ℝ) * F m := by
    have hcongr : ∑ r ∈ Sᶜ, F (m ||| maskOfPrime p o r.val) = ∑ _r ∈ Sᶜ, F m := by
      apply Finset.sum_congr rfl; intro r hr
      have hnot : ∀ idx : Fin o, r ≠ f idx := by
        intro idx heq
        have : r ∈ S := Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, heq.symm⟩
        exact (Finset.mem_compl.mp hr) this
      rw [hmiss r hnot, Nat.or_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcompl_card]
  rw [h1, h2, add_comm]

theorem prime_collapse_cert (p o : ℕ) (_hp : 0 < p)
    (h1 : (List.range o).all (fun idx =>
      let r := powMod 2 idx p
      r < p && (findPowIdx p r o == some idx)) = true)
    (h2 : (List.range p).all (fun r =>
      match findPowIdx p r o with
      | none => true
      | some idx => idx < o && (powMod 2 idx p == r)) = true)
    (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin p, F (m ||| maskOfPrime p o r.val) =
      ((p - o : ℕ) : ℝ) * F m + ∑ idx : Fin o, F (m ||| primeMask o idx.val) := by
  apply prime_collapse_gen F m
  have hf_lt : ∀ idx : Fin o, powMod 2 idx.val p < p := fun idx => by
    have h := List.all_eq_true.mp h1 idx.val (List.mem_range.mpr idx.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hf_find : ∀ idx : Fin o, findPowIdx p (powMod 2 idx.val p) o = some idx.val := fun idx => by
    have h := List.all_eq_true.mp h1 idx.val (List.mem_range.mpr idx.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  refine ⟨fun idx => ⟨powMod 2 idx.val p, hf_lt idx⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have hv : powMod 2 i.val p = powMod 2 j.val p := congrArg Fin.val hij
    have hfi := hf_find i; rw [hv, hf_find j] at hfi
    exact Fin.ext (Option.some.inj hfi).symm
  · intro idx
    simp only [maskOfPrime, hf_find idx]
  · intro r hne
    unfold maskOfPrime
    have h := List.all_eq_true.mp h2 r.val (List.mem_range.mpr r.isLt)
    cases hfd : findPowIdx p r.val o with
    | none => rfl
    | some idx =>
      rw [hfd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exfalso
      exact hne ⟨idx, h.1⟩ (Fin.ext h.2.symm)

theorem maskOfPrime_bit_cert (p o : ℕ) (hp : 1 < p) (ho : 0 < o)
    (hpow_o : powMod 2 o p = 1)
    (hchk : (List.range p).all (fun r =>
      (List.range o).all (fun idx =>
        (findPowIdx p r o == some idx) == (powMod 2 idx p == r))) = true) :
    ∀ (r : Fin p) (c : Fin 120),
      (maskOfPrime p o r.val).testBit c.val = true ↔ (r.val : ZMod p) = (2 : ZMod p) ^ c.val := by
  intro r c
  have h1 := List.all_eq_true.mp hchk r.val (List.mem_range.mpr r.isLt)
  have hcm : c.val % o < o := Nat.mod_lt c.val ho
  have h2 := List.all_eq_true.mp h1 (c.val % o) (List.mem_range.mpr hcm)
  have h2' : findPowIdx p r.val o = some (c.val % o) ↔ powMod 2 (c.val % o) p = r.val := by
    simp only [beq_iff_eq] at h2
    have h2b := congrArg (· = true) h2
    exact iff_of_eq (by simpa only [beq_iff_eq] using h2b)
  have hbit : (maskOfPrime p o r.val).testBit c.val = true ↔ findPowIdx p r.val o = some (c.val % o) := by
    unfold maskOfPrime
    cases hfd : findPowIdx p r.val o with
    | none => simp
    | some idx =>
      rw [testBit_primeMask o idx c.val c.isLt]
      simp only [beq_iff_eq, Option.some.injEq]
      exact eq_comm
  rw [hbit, h2', powMod_eq hp]
  have h2o : (2 : ZMod p) ^ o = 1 := (zmod_two_pow_eq_one_iff hp).mpr hpow_o
  have h2c : (2 : ZMod p) ^ c.val = (2 : ZMod p) ^ (c.val % o) := by
    conv_lhs => rw [← Nat.div_add_mod c.val o]
    rw [pow_add, pow_mul, h2o, one_pow, one_mul]
  rw [h2c]
  constructor
  · intro heq
    have hcast : ((2 ^ (c.val % o) : ℕ) : ZMod p) = ((r.val : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', heq, Nat.mod_eq_of_lt r.isLt]
    simpa using hcast.symm
  · intro heq
    have hcast : ((2 ^ (c.val % o) : ℕ) : ZMod p) = ((r.val : ℕ) : ZMod p) := by simpa using heq.symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt r.isLt] at hcast
    exact hcast

theorem prime_bit_13 : ∀ (r : Fin 13) (c : Fin 120),
    (maskOfPrime 13 12 r.val).testBit c.val = true ↔ (r.val : ZMod 13) = 2 ^ c.val :=
  maskOfPrime_bit_cert 13 12 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_11 : ∀ (r : Fin 11) (c : Fin 120),
    (maskOfPrime 11 10 r.val).testBit c.val = true ↔ (r.val : ZMod 11) = 2 ^ c.val :=
  maskOfPrime_bit_cert 11 10 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_3 : ∀ (r : Fin 3) (c : Fin 120),
    (maskOfPrime 3 2 r.val).testBit c.val = true ↔ (r.val : ZMod 3) = 2 ^ c.val :=
  maskOfPrime_bit_cert 3 2 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_17 : ∀ (r : Fin 17) (c : Fin 120),
    (maskOfPrime 17 8 r.val).testBit c.val = true ↔ (r.val : ZMod 17) = 2 ^ c.val :=
  maskOfPrime_bit_cert 17 8 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_5 : ∀ (r : Fin 5) (c : Fin 120),
    (maskOfPrime 5 4 r.val).testBit c.val = true ↔ (r.val : ZMod 5) = 2 ^ c.val :=
  maskOfPrime_bit_cert 5 4 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_7 : ∀ (r : Fin 7) (c : Fin 120),
    (maskOfPrime 7 3 r.val).testBit c.val = true ↔ (r.val : ZMod 7) = 2 ^ c.val :=
  maskOfPrime_bit_cert 7 3 (by decide) (by decide) (by decide) (by decide)

theorem prime_bit_31 : ∀ (r : Fin 31) (c : Fin 120),
    (maskOfPrime 31 5 r.val).testBit c.val = true ↔ (r.val : ZMod 31) = 2 ^ c.val :=
  maskOfPrime_bit_cert 31 5 (by decide) (by decide) (by decide) (by decide)

theorem prime_col_13 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 13, F (m ||| maskOfPrime 13 12 r.val) =
      ((13 - 12 : ℕ) : ℝ) * F m + ∑ idx : Fin 12, F (m ||| primeMask 12 idx.val) :=
  prime_collapse_cert 13 12 (by decide) (by decide) (by decide) F m

theorem prime_col_11 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 11, F (m ||| maskOfPrime 11 10 r.val) =
      ((11 - 10 : ℕ) : ℝ) * F m + ∑ idx : Fin 10, F (m ||| primeMask 10 idx.val) :=
  prime_collapse_cert 11 10 (by decide) (by decide) (by decide) F m

theorem prime_col_3 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 3, F (m ||| maskOfPrime 3 2 r.val) =
      ((3 - 2 : ℕ) : ℝ) * F m + ∑ idx : Fin 2, F (m ||| primeMask 2 idx.val) :=
  prime_collapse_cert 3 2 (by decide) (by decide) (by decide) F m

theorem prime_col_17 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 17, F (m ||| maskOfPrime 17 8 r.val) =
      ((17 - 8 : ℕ) : ℝ) * F m + ∑ idx : Fin 8, F (m ||| primeMask 8 idx.val) :=
  prime_collapse_cert 17 8 (by decide) (by decide) (by decide) F m

theorem prime_col_5 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 5, F (m ||| maskOfPrime 5 4 r.val) =
      ((5 - 4 : ℕ) : ℝ) * F m + ∑ idx : Fin 4, F (m ||| primeMask 4 idx.val) :=
  prime_collapse_cert 5 4 (by decide) (by decide) (by decide) F m

theorem prime_col_7 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 7, F (m ||| maskOfPrime 7 3 r.val) =
      ((7 - 3 : ℕ) : ℝ) * F m + ∑ idx : Fin 3, F (m ||| primeMask 3 idx.val) :=
  prime_collapse_cert 7 3 (by decide) (by decide) (by decide) F m

theorem prime_col_31 (F : ℕ → ℝ) (m : ℕ) :
    ∑ r : Fin 31, F (m ||| maskOfPrime 31 5 r.val) =
      ((31 - 5 : ℕ) : ℝ) * F m + ∑ idx : Fin 5, F (m ||| primeMask 5 idx.val) :=
  prime_collapse_cert 31 5 (by decide) (by decide) (by decide) F m

/-! ### 6. 7-Prime CRT Bijection `Fin L_MOD ≃ Fin 13 × Fin 11 × Fin 3 × Fin 17 × Fin 5 × Fin 7 × Fin 31` -/

def maskOfRes (r13 : Fin 13) (r11 : Fin 11) (r3 : Fin 3) (r17 : Fin 17)
    (r5 : Fin 5) (r7 : Fin 7) (r31 : Fin 31) : ℕ :=
  ((((((0 ||| maskOfPrime 13 12 r13.val) ||| maskOfPrime 11 10 r11.val) |||
       maskOfPrime 3 2 r3.val) ||| maskOfPrime 17 8 r17.val) |||
       maskOfPrime 5 4 r5.val) ||| maskOfPrime 7 3 r7.val) ||| maskOfPrime 31 5 r31.val

def maskOfFin (k : Fin L_MOD) : ℕ :=
  maskOfRes ⟨k.val % 13, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 17, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
            ⟨k.val % 31, Nat.mod_lt _ (by decide)⟩

theorem isGoodRes_iff_testBit (k : Fin L_MOD) (c : Fin PER) :
    isGoodRes k c ↔ (maskOfFin k).testBit c.val = false := by
  let c' : Fin 120 := ⟨c.val, c.isLt⟩
  have hmod : ∀ p : ℕ, ((k.val % p : ℕ) : ZMod p) = (k.val : ZMod p) := fun p => by
    rw [ZMod.natCast_mod]
  have h13 : (maskOfPrime 13 12 (k.val % 13)).testBit c.val = true ↔ (k.val : ZMod 13) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_13 ⟨k.val % 13, Nat.mod_lt _ (by decide)⟩ c'
  have h11 : (maskOfPrime 11 10 (k.val % 11)).testBit c.val = true ↔ (k.val : ZMod 11) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_11 ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩ c'
  have h3 : (maskOfPrime 3 2 (k.val % 3)).testBit c.val = true ↔ (k.val : ZMod 3) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_3 ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩ c'
  have h17 : (maskOfPrime 17 8 (k.val % 17)).testBit c.val = true ↔ (k.val : ZMod 17) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_17 ⟨k.val % 17, Nat.mod_lt _ (by decide)⟩ c'
  have h5 : (maskOfPrime 5 4 (k.val % 5)).testBit c.val = true ↔ (k.val : ZMod 5) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_5 ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩ c'
  have h7 : (maskOfPrime 7 3 (k.val % 7)).testBit c.val = true ↔ (k.val : ZMod 7) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_7 ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩ c'
  have h31 : (maskOfPrime 31 5 (k.val % 31)).testBit c.val = true ↔ (k.val : ZMod 31) = 2 ^ c.val := by
    simpa only [c', hmod] using prime_bit_31 ⟨k.val % 31, Nat.mod_lt _ (by decide)⟩ c'
  unfold isGoodRes maskOfFin maskOfRes
  dsimp only
  simp only [Nat.zero_or, Nat.testBit_or, Bool.eq_false_iff, Bool.or_eq_true, not_or, ne_eq]
  rw [h13, h11, h3, h17, h5, h7, h31]
  constructor
  · rintro ⟨a3, a5, a7, a11, a13, a17, a31⟩
    exact ⟨⟨⟨⟨⟨⟨a13, a11⟩, a3⟩, a17⟩, a5⟩, a7⟩, a31⟩
  · rintro ⟨⟨⟨⟨⟨⟨a13, a11⟩, a3⟩, a17⟩, a5⟩, a7⟩, a31⟩
    exact ⟨a3, a5, a7, a11, a13, a17, a31⟩

theorem goodCount_eq_mask (k : Fin L_MOD) : goodCount k = goodCountMask (maskOfFin k) := by
  rw [goodCountMask_eq_card]
  unfold goodCount
  apply Finset.card_bij (fun (c : Fin PER) _ => (⟨c.val, c.isLt⟩ : Fin 120))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (isGoodRes_iff_testBit k c).mp hc
  · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg Fin.val h)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨c.val, c.isLt⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isGoodRes_iff_testBit k ⟨c.val, c.isLt⟩).mpr hc

theorem sqSum_eq_mask (k : Fin L_MOD) (i : Fin 16) :
    sqSum k (div120 i) = sqSumMask (maskOfFin k) (div120 i) := by
  have hg : 0 < div120 i ∧ div120 i ∣ 120 := by
    fin_cases i <;> exact ⟨by decide, by decide⟩
  rw [sqSumMask_eq_sum _ _ hg.1 hg.2]
  unfold sqSum
  apply Finset.sum_congr rfl; intro r _
  congr 1
  apply Finset.card_bij (fun (c : Fin PER) _ => (⟨c.val, c.isLt⟩ : Fin 120))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨(isGoodRes_iff_testBit k c).mp hc.1, hc.2⟩
  · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg Fin.val h)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨c.val, c.isLt⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(isGoodRes_iff_testBit k ⟨c.val, c.isLt⟩).mpr hc.1, hc.2⟩

theorem sum_fin_L_MOD_eq_crt (F : ℕ → ℝ) :
    ∑ k : Fin L_MOD, F (maskOfFin k) =
      ∑ r13 : Fin 13, ∑ r11 : Fin 11, ∑ r3 : Fin 3, ∑ r17 : Fin 17,
      ∑ r5 : Fin 5, ∑ r7 : Fin 7, ∑ r31 : Fin 31,
        F (maskOfRes r13 r11 r3 r17 r5 r7 r31) := by
  -- Build exact CRT equivalence `ZMod L_MOD ≃ ZMod 13 × (ZMod 11 × ...)` via `ZMod.chineseRemainder`!
  let e1 : ZMod (13 * (11 * (3 * (17 * (5 * (7 * 31)))))) ≃+*
      ZMod 13 × ZMod (11 * (3 * (17 * (5 * (7 * 31))))) :=
    ZMod.chineseRemainder (by decide)
  let e2 : ZMod (11 * (3 * (17 * (5 * (7 * 31))))) ≃+*
      ZMod 11 × ZMod (3 * (17 * (5 * (7 * 31)))) :=
    ZMod.chineseRemainder (by decide)
  let e3 : ZMod (3 * (17 * (5 * (7 * 31)))) ≃+* ZMod 3 × ZMod (17 * (5 * (7 * 31))) :=
    ZMod.chineseRemainder (by decide)
  let e4 : ZMod (17 * (5 * (7 * 31))) ≃+* ZMod 17 × ZMod (5 * (7 * 31)) :=
    ZMod.chineseRemainder (by decide)
  let e5 : ZMod (5 * (7 * 31)) ≃+* ZMod 5 × ZMod (7 * 31) :=
    ZMod.chineseRemainder (by decide)
  let e6 : ZMod (7 * 31) ≃+* ZMod 7 × ZMod 31 :=
    ZMod.chineseRemainder (by decide)
  have hL : L_MOD = 13 * (11 * (3 * (17 * (5 * (7 * 31))))) := rfl
  let toTuple : Fin L_MOD → Fin 13 × Fin 11 × Fin 3 × Fin 17 × Fin 5 × Fin 7 × Fin 31 :=
    fun k =>
      (⟨k.val % 13, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 17, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩,
       ⟨k.val % 31, Nat.mod_lt _ (by decide)⟩)
  have hinj : Function.Injective toTuple := by
    intro a b hab
    have h13 : a.val % 13 = b.val % 13 := congrArg (fun t => t.1.val) hab
    have h11 : a.val % 11 = b.val % 11 := congrArg (fun t => t.2.1.val) hab
    have h3 : a.val % 3 = b.val % 3 := congrArg (fun t => t.2.2.1.val) hab
    have h17 : a.val % 17 = b.val % 17 := congrArg (fun t => t.2.2.2.1.val) hab
    have h5 : a.val % 5 = b.val % 5 := congrArg (fun t => t.2.2.2.2.1.val) hab
    have h7 : a.val % 7 = b.val % 7 := congrArg (fun t => t.2.2.2.2.2.1.val) hab
    have h31 : a.val % 31 = b.val % 31 := congrArg (fun t => t.2.2.2.2.2.2.val) hab
    have hz : ∀ p : ℕ, a.val % p = b.val % p → (a.val : ZMod p) = (b.val : ZMod p) := fun p hp =>
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hp
    have hstep : ∀ {m n : ℕ} (hcop : Nat.Coprime m n),
        (a.val : ZMod m) = (b.val : ZMod m) → (a.val : ZMod n) = (b.val : ZMod n) →
        (a.val : ZMod (m * n)) = (b.val : ZMod (m * n)) := by
      intro m n hcop hm hn
      let e := ZMod.chineseRemainder hcop
      apply e.injective
      have ha : e (a.val : ZMod (m * n)) = ((a.val : ZMod m), (a.val : ZMod n)) := map_natCast e a.val
      have hb : e (b.val : ZMod (m * n)) = ((b.val : ZMod m), (b.val : ZMod n)) := map_natCast e b.val
      rw [ha, hb, hm, hn]
    have h7_31 := hstep (m := 7) (n := 31) (by decide) (hz 7 h7) (hz 31 h31)
    have h5_ := hstep (m := 5) (n := 7 * 31) (by decide) (hz 5 h5) h7_31
    have h17_ := hstep (m := 17) (n := 5 * (7 * 31)) (by decide) (hz 17 h17) h5_
    have h3_ := hstep (m := 3) (n := 17 * (5 * (7 * 31))) (by decide) (hz 3 h3) h17_
    have h11_ := hstep (m := 11) (n := 3 * (17 * (5 * (7 * 31)))) (by decide) (hz 11 h11) h3_
    have h13_ : (a.val : ZMod L_MOD) = (b.val : ZMod L_MOD) :=
      hstep (m := 13) (n := 11 * (3 * (17 * (5 * (7 * 31))))) (by decide) (hz 13 h13) h11_
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h13_
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact Fin.ext hmod
  have hbij : Function.Bijective toTuple :=
    (Fintype.bijective_iff_injective_and_card toTuple).mpr
      ⟨hinj, by simp only [Fintype.card_fin, Fintype.card_prod]; decide⟩
  let eqv := Equiv.ofBijective toTuple hbij
  have hsum := Equiv.sum_comp eqv (fun t => F (maskOfRes t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2))
  change ∑ k : Fin L_MOD, F (maskOfFin k) =
    ∑ t : Fin 13 × Fin 11 × Fin 3 × Fin 17 × Fin 5 × Fin 7 × Fin 31,
      F (maskOfRes t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) at hsum
  rw [hsum]
  simp only [Fintype.sum_prod_type]

/-! ### 7. Final Analytic Bound Lemma (Mathlib `Real.log_two_gt_d9/lt_d9` + 5-line `M * R0_tail`) -/

theorem log2_bounds :
    (6931471803 : ℝ) / 10000000000 < Real.log 2 ∧
    Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
  constructor
  · -- Lower bound: `exp(6931471803 / 10^10) = exp(x_lo)^16 < 2` via `Real.exp_bound'` (`n = 8`).
    set x : ℝ := (6931471803 : ℝ) / 160000000000
    have hexp_le : Real.exp x ≤ (104427378242 : ℝ) / 100000000000 := by
      have hb := Real.exp_bound' (x := x) (by unfold x; positivity) (by unfold x; norm_num) (by decide : 0 < 8)
      have hnum : (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) +
          x ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) ≤
          (104427378242 : ℝ) / 100000000000 := by
        norm_num [x, Finset.sum_range_succ, Nat.factorial]
      exact le_trans hb hnum
    have hpow : Real.exp ((6931471803 : ℝ) / 10000000000) < 2 := by
      have h16 : (6931471803 : ℝ) / 10000000000 = ((16 : ℕ) : ℝ) * x := by unfold x; norm_num
      rw [h16, Real.exp_nat_mul]
      have hle : Real.exp x ^ 16 ≤ ((104427378242 : ℝ) / 100000000000) ^ 16 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hexp_le 16
      have hlt : ((104427378242 : ℝ) / 100000000000) ^ 16 < 2 := by norm_num
      exact lt_of_le_of_lt hle hlt
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hpow
  · -- Upper bound: `2 < exp(x_hi)^16 = exp(6931471808 / 10^10)` via `Real.sum_le_exp_of_nonneg` (`n = 8`).
    set x : ℝ := (6931471808 : ℝ) / 160000000000
    have hexp_ge : (104427378243 : ℝ) / 100000000000 ≤ Real.exp x := by
      have hb := Real.sum_le_exp_of_nonneg (x := x) (by unfold x; positivity) 8
      have hnum : (104427378243 : ℝ) / 100000000000 ≤ ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) := by
        norm_num [x, Finset.sum_range_succ, Nat.factorial]
      exact le_trans hnum hb
    have hpow : (2 : ℝ) < Real.exp ((6931471808 : ℝ) / 10000000000) := by
      have h16 : (6931471808 : ℝ) / 10000000000 = ((16 : ℕ) : ℝ) * x := by unfold x; norm_num
      rw [h16, Real.exp_nat_mul]
      have hle : ((104427378243 : ℝ) / 100000000000) ^ 16 ≤ Real.exp x ^ 16 :=
        pow_le_pow_left₀ (by norm_num) hexp_ge 16
      have hlt : (2 : ℝ) < ((104427378243 : ℝ) / 100000000000) ^ 16 := by norm_num
      exact lt_of_lt_of_le hlt hle
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hpow

theorem final_analytic_step {d C0 : ℝ} {Btrue Bcop Bhi : Fin 16 → ℝ} {R0lo : ℝ}
    {j : Fin L_MOD → ℕ} (hj : ∀ k, 1 ≤ j k)
    (hC0 : 0 < C0 ∧ C0 ≤ (66016181585 : ℝ) / 100000000000)
    (hBcop_nonneg : ∀ i : Fin 16, 0 ≤ Bcop i)
    (hBcop_le : ∀ i : Fin 16, Bcop i ≤ Btrue i)
    (hBcop_hi : ∀ i : Fin 16, Bcop i ≤ Bhi i)
    (hKP : ∑ i : Fin 16, (Btrue i - Bcop i) / (div120 i : ℝ) + R0lo ≤ (193780 : ℝ) / 100000)
    (hMom :
      let kap : ℝ := C0 * P_ELL / ((PER : ℝ) * Real.log 2)
      let nu : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * Real.log 2)
      (1 / (L_MOD : ℝ)) * ∑ k : Fin L_MOD,
        ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
         (8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1))) *
           ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ)) * nu ≤ d)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM_dom : ∀ i : Fin 16,
      let kap_hi : ℝ := ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000))
      (div120 i : ℝ) * (∑ k : Fin L_MOD,
        (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ)) ≤ M)
    (hFinal :
      let kap_hi : ℝ := ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000))
      let nu_lo : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * ((6931471808 : ℝ) / 10000000000))
      (10834 : ℝ) / 100000 ≤
        (1 / (L_MOD : ℝ)) *
          ((∑ k : Fin L_MOD,
              ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
               (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) *
                 ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ))) -
           M * ((193780 : ℝ) / 100000 - R0lo)) * nu_lo) :
    (10834 : ℝ) / 100000 ≤ d := by
  have ⟨hlog_lo, hlog_hi⟩ := log2_bounds
  have hlog_pos : 0 < Real.log 2 := by linarith
  set kap : ℝ := C0 * P_ELL / ((PER : ℝ) * Real.log 2)
  set nu : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * Real.log 2)
  set kap_hi : ℝ := ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000))
  set nu_lo : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * ((6931471808 : ℝ) / 10000000000))
  have hPell_pos : 0 < P_ELL := by unfold P_ELL; positivity
  have hkap_le : kap ≤ kap_hi := by
    have hnum : C0 * P_ELL ≤ ((66016181585 : ℝ) / 100000000000) * P_ELL :=
      mul_le_mul_of_nonneg_right hC0.2 (le_of_lt hPell_pos)
    have hden : (PER : ℝ) * ((6931471803 : ℝ) / 10000000000) ≤ (PER : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog_lo) (by positivity)
    exact div_le_div₀ (by positivity) hnum (by unfold PER; positivity) hden
  have hnu_le : nu_lo ≤ nu := by
    have hden : (PER : ℝ) * Real.log 2 ≤ (PER : ℝ) * ((6931471808 : ℝ) / 10000000000) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog_hi) (by positivity)
    exact div_le_div_of_nonneg_left (by unfold L_MOD PHI_L; positivity)
      (mul_pos (by unfold PER; positivity) hlog_pos) hden
  have hnu_lo_pos : 0 < nu_lo := by unfold nu_lo L_MOD PHI_L PER; positivity
  have hL_pos : (0 : ℝ) < (L_MOD : ℝ) := by unfold L_MOD; positivity
  -- Let α i := Btrue i - Bcop i ≥ 0, so Btrue i ≤ Bhi i + α i and ∑ α i / div120 i ≤ 193780/100000 - R0lo.
  let α : Fin 16 → ℝ := fun i => Btrue i - Bcop i
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i => sub_nonneg.mpr (hBcop_le i)
  have hBtrue_le : ∀ i, Btrue i ≤ Bhi i + α i := fun i => by simp only [α]; linarith [hBcop_hi i]
  have hα_sum : ∑ i : Fin 16, α i / (div120 i : ℝ) ≤ (193780 : ℝ) / 100000 - R0lo := by linarith
  -- Bound the tail term `∑ k, coeff_k * ∑ i, α i * sqSum k (div120 i) ≤ M * ((193780/100000) - R0lo)`!
  have htail_le : ∑ k : Fin L_MOD,
      (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, α i * (sqSum k (div120 i) : ℝ) ≤
      M * ((193780 : ℝ) / 100000 - R0lo) := by
    have hswap : ∑ k : Fin L_MOD,
        (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, α i * (sqSum k (div120 i) : ℝ) =
        ∑ i : Fin 16, (α i / (div120 i : ℝ)) *
          ((div120 i : ℝ) * ∑ k : Fin L_MOD,
            (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have hgi : (div120 i : ℝ) ≠ 0 := by
        have : 0 < div120 i := by fin_cases i <;> decide
        exact_mod_cast Nat.ne_of_gt this
      apply Finset.sum_congr rfl; intro k _
      field_simp [hgi]
    rw [hswap]
    have h1 : ∑ i : Fin 16, (α i / (div120 i : ℝ)) *
        ((div120 i : ℝ) * ∑ k : Fin L_MOD,
          (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ)) ≤
        ∑ i : Fin 16, (α i / (div120 i : ℝ)) * M := by
      apply Finset.sum_le_sum; intro i _
      have hgi_pos : (0 : ℝ) < (div120 i : ℝ) := by
        have : 0 < div120 i := by fin_cases i <;> decide
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left (hM_dom i) (div_nonneg (hα_nonneg i) (le_of_lt hgi_pos))
    rw [← Finset.sum_mul, mul_comm _ M] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hα_sum hM_nonneg)
  -- Compare `∑ k` inner sum (with kap, Btrue) against (kap_hi, Bhi) - M * R0tail!
  set S_inner_true : ℝ := ∑ k : Fin L_MOD,
    ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
     (8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ))
  set S_inner_lo : ℝ := (∑ k : Fin L_MOD,
    ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
     (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ))) -
    M * ((193780 : ℝ) / 100000 - R0lo)
  have hS_le : S_inner_lo ≤ S_inner_true := by
    have hstep1 : ∑ k : Fin L_MOD,
        (8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ) ≤
        ∑ k : Fin L_MOD,
        (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, (Bhi i + α i) * (sqSum k (div120 i) : ℝ) := by
      apply Finset.sum_le_sum; intro k _
      have hjk : (0 : ℝ) < (j k : ℝ) * ((j k : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (j k : ℝ) := by exact_mod_cast hj k
        positivity
      have hB_pos : ∀ i, 0 ≤ Btrue i := fun i => le_trans (hBcop_nonneg i) (hBcop_le i)
      have hq_nonneg : 0 ≤ ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hB_pos i) (by positivity)
      have hq_le : ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ) ≤
          ∑ i : Fin 16, (Bhi i + α i) * (sqSum k (div120 i) : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hBtrue_le i) (by positivity)
      have hc_le : 8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1)) ≤ 8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hjk)
      have hc_nonneg : 0 ≤ 8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1)) := by
        have : 0 ≤ kap_hi := by unfold kap_hi PER; positivity
        positivity
      exact le_trans (mul_le_mul_of_nonneg_right hc_le hq_nonneg) (mul_le_mul_of_nonneg_left hq_le hc_nonneg)
    have hsplit : ∑ k : Fin L_MOD,
        (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, (Bhi i + α i) * (sqSum k (div120 i) : ℝ) =
        (∑ k : Fin L_MOD, (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ)) +
        (∑ k : Fin L_MOD, (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * ∑ i : Fin 16, α i * (sqSum k (div120 i) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    simp only [S_inner_lo, S_inner_true, Finset.sum_sub_distrib] at *
    linarith
  have hS_lo_pos : 0 ≤ S_inner_lo := by
    have hpos : (0 : ℝ) < (10834 : ℝ) / 100000 := by norm_num
    have hprod_pos : 0 < (1 / (L_MOD : ℝ)) * S_inner_lo * nu_lo := lt_of_lt_of_le hpos hFinal
    have hfac_pos : 0 < (1 / (L_MOD : ℝ)) * nu_lo := by positivity
    nlinarith
  have h1 : (1 / (L_MOD : ℝ)) * S_inner_lo * nu_lo ≤ (1 / (L_MOD : ℝ)) * S_inner_true * nu := by
    have ha : (1 / (L_MOD : ℝ)) * S_inner_lo ≤ (1 / (L_MOD : ℝ)) * S_inner_true :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    exact mul_le_mul ha hnu_le (le_of_lt hnu_lo_pos) (mul_nonneg (by positivity) (le_trans hS_lo_pos hS_le))
  have hMom' : (1 / (L_MOD : ℝ)) * S_inner_true * nu ≤ d := by
    have hrew : (1 / (L_MOD : ℝ)) * ∑ k : Fin L_MOD,
        ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
         (8 * kap / ((j k : ℝ) * ((j k : ℝ) + 1))) *
           ∑ i : Fin 16, Btrue i * (sqSum k (div120 i) : ℝ)) * nu =
        (1 / (L_MOD : ℝ)) * S_inner_true * nu := by
      rw [← Finset.sum_mul]; ring
    linarith
  exact le_trans hFinal (le_trans h1 hMom')

end RomanoffC45aLB
