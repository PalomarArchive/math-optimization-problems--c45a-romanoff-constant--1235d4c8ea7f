module

public import C45a.Defs
public import C45a.Theory
public import C45a.OrbitsTheory

@[expose] public section

namespace RomanoffC45aLB

/-! ### 1. Shift invariance preservation across each of the 7 prime orbit steps -/

theorem rotMask_lt (s m : ℕ) : rotMask s m < 2 ^ 120 := by
  unfold rotMask POW2_120
  set m' := m % 2 ^ 120
  set s' := s % 120
  have hs'_lt : s' < 120 := Nat.mod_lt s (by decide)
  have hm'_lt : m' < 2 ^ 120 := Nat.mod_lt m (by positivity)
  dsimp only
  split_ifs
  · exact hm'_lt
  · have hdiv : m' / 2 ^ s' < 2 ^ (120 - s') := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (le_of_lt hs'_lt)]
      exact hm'_lt
    have hmod : m' % 2 ^ s' < 2 ^ s' := Nat.mod_lt m' (by positivity)
    have hmul : (m' % 2 ^ s' + 1) * 2 ^ (120 - s') ≤ 2 ^ s' * 2 ^ (120 - s') :=
      Nat.mul_le_mul_right _ hmod
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hs'_lt)] at hmul
    have hstep : m' / 2 ^ s' + m' % 2 ^ s' * 2 ^ (120 - s') < (m' % 2 ^ s' + 1) * 2 ^ (120 - s') := by
      have : (m' % 2 ^ s' + 1) * 2 ^ (120 - s') = 2 ^ (120 - s') + m' % 2 ^ s' * 2 ^ (120 - s') := by ring
      omega
    exact lt_of_lt_of_le hstep hmul

theorem testBit_rotMask_ge (s m c : ℕ) (hc : 120 ≤ c) :
    (rotMask s m).testBit c = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt
    (lt_of_lt_of_le (rotMask_lt s m) (Nat.pow_le_pow_right (by omega) hc))]
  rfl

theorem testBit_primeMask_ge (o r c : ℕ) (hc : 120 ≤ c) :
    (primeMask o r).testBit c = false := by
  unfold primeMask
  rw [testBit_primeMaskPow2]
  simp; intro _ h; omega

theorem rotMask_or_primeMask (s m o idx : ℕ) (ho : 0 < o) (hdvd : o ∣ 120) (hidx : idx < o) :
    rotMask s (m ||| primeMask o idx) =
      rotMask s m ||| primeMask o ((idx + (o - s % o)) % o) := by
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < 120
  · rw [testBit_rotMask s _ c hc, Nat.testBit_or, Nat.testBit_or,
        testBit_rotMask s m c hc,
        testBit_primeMask o idx ((c + s) % 120) (Nat.mod_lt _ (by decide)),
        testBit_primeMask o _ c hc,
        Nat.mod_mod_of_dvd (c + s) hdvd]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hcs : (c % o + s) % o = idx := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h
      have h1 := add_sub_mod_cancel ho (c % o) s (Nat.mod_lt c ho)
      rw [Nat.add_mod (c % o + s) (o - s % o) o, hcs] at h1
      rw [Nat.add_mod idx (o - s % o) o, Nat.mod_eq_of_lt hidx]
      exact h1.symm
    · intro h
      have h1 := add_inv_mod_cancel ho idx s hidx
      rw [Nat.add_mod c s o, h]
      simpa only [Nat.add_mod, Nat.mod_mod] using h1
  · have hge : 120 ≤ c := by omega
    rw [testBit_rotMask_ge s _ c hge, Nat.testBit_or,
        testBit_rotMask_ge s m c hge, testBit_primeMask_ge o _ c hge]
    rfl

theorem shiftInvariant_primeStep {F : ℕ → ℝ} (hF : ShiftInvariant F)
    {p o : ℕ} (ho : 0 < o) (hdvd : o ∣ 120)
    (hcol : ∀ m, ∑ r : Fin p, F (m ||| maskOfPrime p o r.val) =
      ((p - o : ℕ) : ℝ) * F m + ∑ idx : Fin o, F (m ||| primeMask o idx.val)) :
    ShiftInvariant (fun m => ∑ r : Fin p, F (m ||| maskOfPrime p o r.val)) := by
  intro s m
  dsimp only
  rw [hcol (rotMask s m), hcol m, hF s m]
  congr 1
  symm
  apply Finset.sum_bij (fun (idx : Fin o) _ =>
    (⟨(idx.val + (o - s % o)) % o, Nat.mod_lt _ ho⟩ : Fin o))
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    have hv : (i₁.val + (o - s % o)) % o = (i₂.val + (o - s % o)) % o := congrArg Fin.val h
    have h1 : (((i₁.val + (o - s % o)) % o) + s) % o =
              (((i₂.val + (o - s % o)) % o) + s) % o := by rw [hv]
    rw [add_inv_mod_cancel ho i₁.val s i₁.isLt, add_inv_mod_cancel ho i₂.val s i₂.isLt] at h1
    exact Fin.ext h1
  · intro y _
    refine ⟨⟨(y.val + s) % o, Nat.mod_lt _ ho⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact add_sub_mod_cancel ho y.val s y.isLt
  · intro idx _
    dsimp only
    rw [← rotMask_or_primeMask s m o idx.val ho hdvd idx.isLt, hF s _]

/-! ### 2. Table-to-Step-List Bridge & Micro-Batched Orbit Step Helpers -/

theorem tableWeightedSum_eq_range (wTab mTab : Table) (G : ℕ → ℝ) :
    tableWeightedSum wTab mTab G =
      ∑ idx ∈ Finset.range 1024, (tableGet wTab idx : ℝ) * G (tableGet mTab idx) := by
  unfold tableWeightedSum
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun (rc : Fin 32 × Fin 32) _ => (rcIdx rc.1 rc.2).val)
  · intro rc _; exact Finset.mem_range.mpr (rcIdx rc.1 rc.2).isLt
  · intro a _ b _ h
    have hrc := rcIdx_inj (Fin.ext h)
    exact Prod.ext hrc.1 hrc.2
  · intro idx hidx
    have hlt : idx < 1024 := Finset.mem_range.mp hidx
    refine ⟨(⟨idx / 32, by omega⟩, ⟨idx % 32, by omega⟩), Finset.mem_univ _, ?_⟩
    simp only [rcIdx]; omega
  · intro _ _; rfl

def checkSrcMatchAux (wTab mTab : Table) : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | idx, [] => (List.range (1024 - idx)).all (fun d => tableGet wTab (idx + d) == 0)
  | idx, (m, w, _) :: rest =>
    idx < 1024 && (tableGet mTab idx == m) && (tableGet wTab idx == w) &&
    checkSrcMatchAux wTab mTab (idx + 1) rest

theorem sum_range_tail_eq_steps (wTab mTab : Table) (G : ℕ → ℝ) :
    ∀ (steps : List (ℕ × ℕ × List (ℕ × ℕ))) (idx : ℕ),
      idx ≤ 1024 →
      checkSrcMatchAux wTab mTab idx steps = true →
      (∑ d ∈ Finset.range (1024 - idx), (tableGet wTab (idx + d) : ℝ) * G (tableGet mTab (idx + d))) =
        (steps.map (fun st => (st.2.1 : ℝ) * G st.1)).sum
  | [], idx, _, hchk => by
    simp only [List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero; intro d hd
    have hlt : d < 1024 - idx := Finset.mem_range.mp hd
    have h0 := List.all_eq_true.mp hchk d (List.mem_range.mpr hlt)
    simp only [beq_iff_eq] at h0
    rw [h0]; simp
  | (m, w, tgts) :: rest, idx, _, hchk => by
    simp only [checkSrcMatchAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hidx_lt, hm⟩, hw⟩, hrest⟩
    have hsub : 1024 - idx = (1024 - (idx + 1)) + 1 := by omega
    rw [hsub, Finset.sum_range_succ']
    simp only [add_zero, hm, hw, List.map_cons, List.sum_cons]
    have hshift : ∑ d ∈ Finset.range (1024 - (idx + 1)),
        (tableGet wTab (idx + (d + 1)) : ℝ) * G (tableGet mTab (idx + (d + 1))) =
        ∑ d ∈ Finset.range (1024 - (idx + 1)),
        (tableGet wTab (idx + 1 + d) : ℝ) * G (tableGet mTab (idx + 1 + d)) := by
      apply Finset.sum_congr rfl; intro d _
      have heq : idx + (d + 1) = idx + 1 + d := by omega
      rw [heq]
    rw [hshift, sum_range_tail_eq_steps wTab mTab G rest (idx + 1) (by omega) hrest, add_comm]

theorem tableWeightedSum_eq_steps {wTab mTab : Table} {steps : List (ℕ × ℕ × List (ℕ × ℕ))}
    (hchk : checkSrcMatchAux wTab mTab 0 steps = true) (G : ℕ → ℝ) :
    tableWeightedSum wTab mTab G = (steps.map (fun st => (st.2.1 : ℝ) * G st.1)).sum := by
  rw [tableWeightedSum_eq_range]
  have h := sum_range_tail_eq_steps wTab mTab G steps 0 (by omega) hchk
  simpa only [Nat.sub_zero, zero_add] using h

def checkFinalPairsSeg (wTab mTab : Table) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | idx, (m, w) :: rest =>
    idx < 1024 && (tableGet mTab idx == m) && (tableGet wTab idx == w) &&
    checkFinalPairsSeg wTab mTab (idx + 1) rest

def checkFinalPairsAux (wTab mTab : Table) : ℕ → List (ℕ × ℕ) → Bool
  | idx, [] => (List.range (1024 - idx)).all (fun d => tableGet wTab (idx + d) == 0)
  | idx, (m, w) :: rest =>
    idx < 1024 && (tableGet mTab idx == m) && (tableGet wTab idx == w) &&
    checkFinalPairsAux wTab mTab (idx + 1) rest

theorem sum_range_tail_eq_pairs (wTab mTab : Table) (F : ℕ → ℝ) :
    ∀ (pairs : List (ℕ × ℕ)) (idx : ℕ),
      idx ≤ 1024 →
      checkFinalPairsAux wTab mTab idx pairs = true →
      (∑ d ∈ Finset.range (1024 - idx), (tableGet wTab (idx + d) : ℝ) * F (tableGet mTab (idx + d))) =
        (pairs.map (fun mw => (mw.2 : ℝ) * F mw.1)).sum
  | [], idx, _, hchk => by
    simp only [List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero; intro d hd
    have hlt : d < 1024 - idx := Finset.mem_range.mp hd
    have h0 := List.all_eq_true.mp hchk d (List.mem_range.mpr hlt)
    simp only [beq_iff_eq] at h0
    rw [h0]; simp
  | (m, w) :: rest, idx, _, hchk => by
    simp only [checkFinalPairsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hidx_lt, hm⟩, hw⟩, hrest⟩
    have hsub : 1024 - idx = (1024 - (idx + 1)) + 1 := by omega
    rw [hsub, Finset.sum_range_succ']
    simp only [add_zero, hm, hw, List.map_cons, List.sum_cons]
    have hshift : ∑ d ∈ Finset.range (1024 - (idx + 1)),
        (tableGet wTab (idx + (d + 1)) : ℝ) * F (tableGet mTab (idx + (d + 1))) =
        ∑ d ∈ Finset.range (1024 - (idx + 1)),
        (tableGet wTab (idx + 1 + d) : ℝ) * F (tableGet mTab (idx + 1 + d)) := by
      apply Finset.sum_congr rfl; intro d _
      have heq : idx + (d + 1) = idx + 1 + d := by omega
      rw [heq]
    rw [hshift, sum_range_tail_eq_pairs wTab mTab F rest (idx + 1) (by omega) hrest, add_comm]

theorem tableWeightedSum_eq_pairs {wTab mTab : Table} {pairs : List (ℕ × ℕ)}
    (hchk : checkFinalPairsAux wTab mTab 0 pairs = true) (F : ℕ → ℝ) :
    tableWeightedSum wTab mTab F = (pairs.map (fun mw => (mw.2 : ℝ) * F mw.1)).sum := by
  rw [tableWeightedSum_eq_range]
  have h := sum_range_tail_eq_pairs wTab mTab F pairs 0 (by omega) hchk
  simpa only [Nat.sub_zero, zero_add] using h

theorem checkFinalPairsAux_append (wTab mTab : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (idx : ℕ),
      checkFinalPairsAux wTab mTab idx (l₁ ++ l₂) =
        (checkFinalPairsSeg wTab mTab idx l₁ && checkFinalPairsAux wTab mTab (idx + l₁.length) l₂)
  | [], l₂, idx => by simp [checkFinalPairsSeg]
  | (m, w) :: xs, l₂, idx => by
    simp only [List.cons_append, checkFinalPairsAux, checkFinalPairsSeg, List.length_cons,
               checkFinalPairsAux_append wTab mTab xs l₂ (idx + 1), Bool.and_assoc]
    have heq : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [heq]

theorem checkFinalPairsSeg_append (wTab mTab : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (idx : ℕ),
      checkFinalPairsSeg wTab mTab idx (l₁ ++ l₂) =
        (checkFinalPairsSeg wTab mTab idx l₁ && checkFinalPairsSeg wTab mTab (idx + l₁.length) l₂)
  | [], l₂, idx => by simp [checkFinalPairsSeg]
  | (m, w) :: xs, l₂, idx => by
    simp only [List.cons_append, checkFinalPairsSeg, List.length_cons,
               checkFinalPairsSeg_append wTab mTab xs l₂ (idx + 1), Bool.and_assoc]
    have heq : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [heq]

def checkSrcMatchSeg (wTab mTab : Table) : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | idx, (m, w, _) :: rest =>
    idx < 1024 && (tableGet mTab idx == m) && (tableGet wTab idx == w) &&
    checkSrcMatchSeg wTab mTab (idx + 1) rest

theorem checkSrcMatchAux_append (wTab mTab : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))) (idx : ℕ),
      checkSrcMatchAux wTab mTab idx (l₁ ++ l₂) =
        (checkSrcMatchSeg wTab mTab idx l₁ && checkSrcMatchAux wTab mTab (idx + l₁.length) l₂)
  | [], l₂, idx => by simp [checkSrcMatchSeg]
  | (m, w, tgts) :: xs, l₂, idx => by
    simp only [List.cons_append, checkSrcMatchAux, checkSrcMatchSeg, List.length_cons,
               checkSrcMatchAux_append wTab mTab xs l₂ (idx + 1), Bool.and_assoc]
    have heq : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [heq]

theorem checkSrcMatchSeg_append (wTab mTab : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))) (idx : ℕ),
      checkSrcMatchSeg wTab mTab idx (l₁ ++ l₂) =
        (checkSrcMatchSeg wTab mTab idx l₁ && checkSrcMatchSeg wTab mTab (idx + l₁.length) l₂)
  | [], l₂, idx => by simp [checkSrcMatchSeg]
  | (m, w, tgts) :: xs, l₂, idx => by
    simp only [List.cons_append, checkSrcMatchSeg, List.length_cons,
               checkSrcMatchSeg_append wTab mTab xs l₂ (idx + 1), Bool.and_assoc]
    have heq : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [heq]

theorem list_all_range_split (P : ℕ → Bool) (a b : ℕ) :
    (List.range (a + b)).all P = ((List.range a).all P && (List.range b).all (fun d => P (a + d))) := by
  rw [List.range_add, List.all_append, List.all_map]
  rfl

theorem zeroTail_split (wTab : Table) (base a b : ℕ)
    (h1 : (List.range a).all (fun d => tableGet wTab (base + d) == 0) = true)
    (h2 : (List.range b).all (fun d => tableGet wTab (base + a + d) == 0) = true) :
    (List.range (a + b)).all (fun d => tableGet wTab (base + d) == 0) = true := by
  rw [list_all_range_split, h1, Bool.true_and]
  simpa only [← Nat.add_assoc] using h2

theorem checkOrbitStep_append (dstMasks : Table) (o : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkOrbitStep dstMasks o (l₁ ++ l₂) =
        (checkOrbitStep dstMasks o l₁ && checkOrbitStep dstMasks o l₂)
  | [], _ => by simp [checkOrbitStep]
  | (_, _, _) :: xs, l₂ => by
    simp only [List.cons_append, checkOrbitStep, checkOrbitStep_append dstMasks o xs l₂,
               Bool.and_assoc]

theorem accumOrbitStep_append (p o : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : Table),
      accumOrbitStep p o acc (l₁ ++ l₂) =
        accumOrbitStep p o (accumOrbitStep p o acc l₁) l₂
  | [], _, _ => rfl
  | (_, _, _) :: xs, l₂, _ => accumOrbitStep_append p o xs l₂ _

/-! ### 3. Pure-`ℕ` Exact Aggregation of the 822 Final Orbits by `j ∈ {1, ..., 34}` -/

def listAddVec (w : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + w * b) :: listAddVec w as bs
  | xs, _ => xs

def listAddStatsAt : List (ℕ × List ℕ) → ℕ → ℕ → ℕ → List ℕ → List (ℕ × List ℕ)
  | [], _, _, _, _ => []
  | (a, sv) :: xs, 0, w, a1, sgs => (a + w * a1, listAddVec w sv sgs) :: xs
  | x :: xs, j + 1, w, a1, sgs => x :: listAddStatsAt xs j w a1 sgs

def initStatsAcc : List (ℕ × List ℕ) :=
  List.replicate 35 (0, List.replicate 16 0)

def accumStats (bgList : List ℕ) (r0Tail : ℕ) :
    List (ℕ × List ℕ) → List (ℕ × ℕ) → List (ℕ × List ℕ)
  | acc, [] => acc
  | acc, (m, w) :: rest =>
    let a1 := goodCountMask m
    let sgs := listDivs120.map (sqSumMask m)
    accumStats bgList r0Tail (listAddStatsAt acc (jFromStats bgList r0Tail a1 sgs) w a1 sgs) rest

def checkStatsBound (bgList : List ℕ) (r0Tail : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (m, _) :: rest => (jOfMask bgList r0Tail m < 35) && checkStatsBound bgList r0Tail rest

/-- Single-pass witness checker verifying `(m, w, a1, sgs)` ONCE per mask. -/
def checkOrbitWitness (bgList : List ℕ) (r0Tail : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (m, _, a1, sgs) :: rest =>
    (goodCountMask m == a1) &&
    (listDivs120.map (sqSumMask m) == sgs) &&
    (jFromStats bgList r0Tail a1 sgs < 35) &&
    checkOrbitWitness bgList r0Tail rest

/-- Fast accumulation using verified literal `(a1, sgs)` witnesses (zero recomputation of `sqSumMask`). -/
def accumWitnessStats (bgList : List ℕ) (r0Tail : ℕ) :
    List (ℕ × List ℕ) → List (ℕ × ℕ × ℕ × List ℕ) → List (ℕ × List ℕ)
  | acc, [] => acc
  | acc, (_, w, a1, sgs) :: rest =>
    accumWitnessStats bgList r0Tail (listAddStatsAt acc (jFromStats bgList r0Tail a1 sgs) w a1 sgs) rest

theorem accumWitnessStats_sound (bgList : List ℕ) (r0Tail : ℕ) :
    ∀ (acc : List (ℕ × List ℕ)) (ws : List (ℕ × ℕ × ℕ × List ℕ)),
      checkOrbitWitness bgList r0Tail ws = true →
      checkStatsBound bgList r0Tail (ws.map (fun x => (x.1, x.2.1))) = true ∧
      accumWitnessStats bgList r0Tail acc ws =
        accumStats bgList r0Tail acc (ws.map (fun x => (x.1, x.2.1)))
  | _, [], _ => ⟨rfl, rfl⟩
  | acc, (m, w, a1, sgs) :: rest, hchk => by
    simp only [checkOrbitWitness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨ha1, hsgs⟩, hj⟩, hrest⟩
    rcases accumWitnessStats_sound bgList r0Tail
        (listAddStatsAt acc (jFromStats bgList r0Tail a1 sgs) w a1 sgs) rest hrest with ⟨hb, ha⟩
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, checkStatsBound, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by unfold jOfMask statsOfMask; dsimp only; rw [ha1, hsgs]; exact hj, hb⟩
    · simp only [List.map_cons, accumWitnessStats, accumStats]
      rw [ha1, hsgs]
      exact ha

theorem accumStats_append (bgList : List ℕ) (r0Tail : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
      accumStats bgList r0Tail acc (l₁ ++ l₂) =
        accumStats bgList r0Tail (accumStats bgList r0Tail acc l₁) l₂
  | [], _, _ => rfl
  | (_, _) :: xs, l₂, _ => accumStats_append bgList r0Tail xs l₂ _

theorem checkStatsBound_append (bgList : List ℕ) (r0Tail : ℕ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)),
      checkStatsBound bgList r0Tail (l₁ ++ l₂) =
        (checkStatsBound bgList r0Tail l₁ && checkStatsBound bgList r0Tail l₂)
  | [], _ => by simp [checkStatsBound]
  | (_, _) :: xs, l₂ => by
    simp only [List.cons_append, checkStatsBound, checkStatsBound_append bgList r0Tail xs l₂,
               Bool.and_assoc]

def statsAccOk (acc : List (ℕ × List ℕ)) : Prop :=
  acc.length = 35 ∧ ∀ p ∈ acc, p.2.length = 16

theorem initStatsAcc_ok : statsAccOk initStatsAcc := by
  refine ⟨by simp [initStatsAcc], ?_⟩
  intro p hp
  simp only [initStatsAcc, List.mem_replicate] at hp
  rw [hp.2]; simp

theorem listAddVec_length (w : ℕ) : ∀ (a b : List ℕ), (listAddVec w a b).length = a.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by simp [listAddVec, listAddVec_length w as bs]

theorem listAddVec_getD (w : ℕ) : ∀ (a b : List ℕ) (i : ℕ),
    i < a.length → i < b.length →
    (listAddVec w a b).getD i 0 = a.getD i 0 + w * b.getD i 0
  | [], _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, hb => by simp at hb
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, ha, hb => by
    simp only [List.length_cons] at ha hb
    simp only [listAddVec, List.getD_cons_succ]
    exact listAddVec_getD w as bs i (by omega) (by omega)

theorem listAddStatsAt_ok {acc : List (ℕ × List ℕ)} (hok : statsAccOk acc)
    (j w a1 : ℕ) (sgs : List ℕ) :
    statsAccOk (listAddStatsAt acc j w a1 sgs) := by
  have hlen : ∀ (l : List (ℕ × List ℕ)) (k : ℕ),
      (listAddStatsAt l k w a1 sgs).length = l.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k; cases k with
      | zero => rfl
      | succ k' => simp [listAddStatsAt, ih k']
  have hmem : ∀ (l : List (ℕ × List ℕ)) (k : ℕ),
      (∀ p ∈ l, p.2.length = 16) → ∀ p ∈ listAddStatsAt l k w a1 sgs, p.2.length = 16 := by
    intro l; induction l with
    | nil => intro _ _ p hp; simp [listAddStatsAt] at hp
    | cons x xs ih =>
      intro k hxs p hp
      cases k with
      | zero =>
        simp only [listAddStatsAt, List.mem_cons] at hp
        rcases hp with rfl | hpxs
        · exact (listAddVec_length w x.2 sgs).trans (hxs x (List.mem_cons_self))
        · exact hxs p (List.mem_cons_of_mem x hpxs)
      | succ k' =>
        simp only [listAddStatsAt, List.mem_cons] at hp
        rcases hp with rfl | hpxs
        · exact hxs x (List.mem_cons_self)
        · exact ih k' (fun q hq => hxs q (List.mem_cons_of_mem x hq)) p hpxs
  exact ⟨(hlen acc j).trans hok.1, hmem acc j hok.2⟩

theorem listAddStatsAt_getD : ∀ (l : List (ℕ × List ℕ)) (j k w a1 : ℕ) (sgs : List ℕ),
    j < l.length → k < l.length →
    (listAddStatsAt l j w a1 sgs).getD k (0, []) =
      if k = j then ((l.getD k (0, [])).1 + w * a1, listAddVec w (l.getD k (0, [])).2 sgs)
      else l.getD k (0, [])
  | [], _, _, _, _, _, hj, _ => by simp at hj
  | _ :: _, 0, 0, _, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, _, _, _, _ => by simp [listAddStatsAt]
  | _ :: _, _ + 1, 0, _, _, _, _, _ => by simp [listAddStatsAt]
  | _ :: xs, j + 1, k + 1, w, a1, sgs, hj, hk => by
    simp only [List.length_cons] at hj hk
    simp only [listAddStatsAt, List.getD_cons_succ, Nat.succ.injEq]
    exact listAddStatsAt_getD xs j k w a1 sgs (by omega) (by omega)

theorem listDivs120_getD (i : Fin 16) : listDivs120.getD i.val 0 = div120 i := by
  fin_cases i <;> rfl

theorem map_sqSumMask_getD (m : ℕ) (i : Fin 16) :
    (listDivs120.map (sqSumMask m)).getD i.val 0 = sqSumMask m (div120 i) := by
  have hi : i.val < listDivs120.length := by simp [listDivs120]
  rw [list_getD_eq_getElem _ i.val 0 (by simp [hi]), List.getElem_map]
  have hget : listDivs120[i.val]'hi = listDivs120.getD i.val 0 :=
    (list_getD_eq_getElem listDivs120 i.val 0 hi).symm
  rw [hget, listDivs120_getD]

noncomputable def statsA1Sum (acc : List (ℕ × List ℕ)) : ℝ :=
  ∑ j : Fin 35,
    (2 / ((j.val : ℝ) + 1)) * ((acc.getD j.val (0, [])).1 : ℝ)

noncomputable def statsSgSum (acc : List (ℕ × List ℕ)) (i : Fin 16) : ℝ :=
  ∑ j : Fin 35,
    if j.val = 0 then 0
    else (1 / ((j.val : ℝ) * ((j.val : ℝ) + 1))) * (((acc.getD j.val (0, [])).2.getD i.val 0 : ℕ) : ℝ)

theorem statsA1Sum_init : statsA1Sum initStatsAcc = 0 := by
  unfold statsA1Sum initStatsAcc
  apply Finset.sum_eq_zero; intro j _
  have hget : (List.replicate 35 (0, List.replicate 16 0)).getD j.val (0, []) = (0, List.replicate 16 0) := by
    rw [list_getD_eq_getElem _ j.val _ (by simp [j.isLt]), List.getElem_replicate]
  rw [hget]; simp

theorem statsSgSum_init (i : Fin 16) : statsSgSum initStatsAcc i = 0 := by
  unfold statsSgSum initStatsAcc
  apply Finset.sum_eq_zero; intro j _
  split_ifs
  · rfl
  · have hget : (List.replicate 35 (0, List.replicate 16 0)).getD j.val (0, []) = (0, List.replicate 16 0) := by
      rw [list_getD_eq_getElem _ j.val _ (by simp [j.isLt]), List.getElem_replicate]
    have hget2 : (List.replicate 16 0).getD i.val 0 = 0 := by
      rw [list_getD_eq_getElem _ i.val 0 (by simp [i.isLt]), List.getElem_replicate]
    rw [hget, hget2]; simp

theorem accumStats_sound (bgList : List ℕ) (r0Tail : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
      statsAccOk acc →
      checkStatsBound bgList r0Tail pairs = true →
      statsAccOk (accumStats bgList r0Tail acc pairs) ∧
      statsA1Sum (accumStats bgList r0Tail acc pairs) =
        statsA1Sum acc +
          (pairs.map (fun mw =>
            (mw.2 : ℝ) * ((2 / ((jOfMask bgList r0Tail mw.1 : ℝ) + 1)) * (goodCountMask mw.1 : ℝ)))).sum ∧
      (∀ i : Fin 16,
        statsSgSum (accumStats bgList r0Tail acc pairs) i =
          statsSgSum acc i +
            (pairs.map (fun mw =>
              (mw.2 : ℝ) * ((1 / ((jOfMask bgList r0Tail mw.1 : ℝ) *
                ((jOfMask bgList r0Tail mw.1 : ℝ) + 1))) * (sqSumMask mw.1 (div120 i) : ℝ)))).sum)
  | [], acc, hok, _ => by simp [accumStats, hok]
  | (m, w) :: rest, acc, hok, hchk => by
    simp only [checkStatsBound, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hj_lt, hrest⟩
    set st := statsOfMask bgList r0Tail m
    have hst1 : st.1 = jOfMask bgList r0Tail m := (jOfMask_eq_stats bgList r0Tail m).symm
    rw [← hst1] at hj_lt
    have hst21 : st.2.1 = goodCountMask m := rfl
    have hst22 : st.2.2 = listDivs120.map (sqSumMask m) := rfl
    have hst22_len : st.2.2.length = 16 := by rw [hst22]; simp [listDivs120]
    have hj_ge1 : 1 ≤ st.1 := by rw [hst1]; exact jOfMask_ge_one bgList r0Tail m
    have hj_lt_acc : st.1 < acc.length := by rw [hok.1]; exact hj_lt
    let acc1 := listAddStatsAt acc st.1 w st.2.1 st.2.2
    have hok1 : statsAccOk acc1 := listAddStatsAt_ok hok st.1 w st.2.1 st.2.2
    have hA1_step : statsA1Sum acc1 = statsA1Sum acc +
        (w : ℝ) * ((2 / ((st.1 : ℝ) + 1)) * (st.2.1 : ℝ)) := by
      unfold statsA1Sum
      let j0 : Fin 35 := ⟨st.1, hj_lt⟩
      have hdiff : ∑ j : Fin 35,
          ((2 / ((j.val : ℝ) + 1)) * ((acc1.getD j.val (0, [])).1 : ℝ) -
           (2 / ((j.val : ℝ) + 1)) * ((acc.getD j.val (0, [])).1 : ℝ)) =
          (w : ℝ) * ((2 / ((st.1 : ℝ) + 1)) * (st.2.1 : ℝ)) := by
        rw [Finset.sum_eq_single j0]
        · rw [listAddStatsAt_getD acc st.1 j0.val w st.2.1 st.2.2 hj_lt_acc (by rw [hok.1]; exact j0.isLt)]
          simp only [j0, ↓reduceIte, Nat.cast_add, Nat.cast_mul]; ring
        · intro j _ hjne
          have hne : j.val ≠ st.1 := fun h => hjne (Fin.ext h)
          rw [listAddStatsAt_getD acc st.1 j.val w st.2.1 st.2.2 hj_lt_acc (by rw [hok.1]; exact j.isLt)]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    have hSg_step : ∀ i : Fin 16, statsSgSum acc1 i = statsSgSum acc i +
        (w : ℝ) * ((1 / ((st.1 : ℝ) * ((st.1 : ℝ) + 1))) * (sqSumMask m (div120 i) : ℝ)) := by
      intro i
      unfold statsSgSum
      let j0 : Fin 35 := ⟨st.1, hj_lt⟩
      have hj0_ne : j0.val ≠ 0 := by simp [j0]; omega
      have hdiff : ∑ j : Fin 35,
          ((if j.val = 0 then (0 : ℝ)
            else (1 / ((j.val : ℝ) * ((j.val : ℝ) + 1))) * (((acc1.getD j.val (0, [])).2.getD i.val 0 : ℕ) : ℝ)) -
           (if j.val = 0 then (0 : ℝ)
            else (1 / ((j.val : ℝ) * ((j.val : ℝ) + 1))) * (((acc.getD j.val (0, [])).2.getD i.val 0 : ℕ) : ℝ))) =
          (w : ℝ) * ((1 / ((st.1 : ℝ) * ((st.1 : ℝ) + 1))) * (sqSumMask m (div120 i) : ℝ)) := by
        rw [Finset.sum_eq_single j0]
        · simp only [hj0_ne, ↓reduceIte]
          rw [listAddStatsAt_getD acc st.1 j0.val w st.2.1 st.2.2 hj_lt_acc (by rw [hok.1]; exact j0.isLt)]
          simp only [j0, ↓reduceIte]
          have hacc_mem : acc.getD st.1 (0, []) ∈ acc := by
            rw [list_getD_eq_getElem acc st.1 _ hj_lt_acc]
            exact List.getElem_mem hj_lt_acc
          have hlen16 : (acc.getD st.1 (0, [])).2.length = 16 := hok.2 _ hacc_mem
          rw [listAddVec_getD w _ st.2.2 i.val (by omega) (by rw [hst22_len]; exact i.isLt)]
          have hsq : st.2.2.getD i.val 0 = sqSumMask m (div120 i) := by rw [hst22]; exact map_sqSumMask_getD m i
          rw [hsq]; push_cast; ring
        · intro j _ hjne
          have hne : j.val ≠ st.1 := fun h => hjne (Fin.ext h)
          rw [listAddStatsAt_getD acc st.1 j.val w st.2.1 st.2.2 hj_lt_acc (by rw [hok.1]; exact j.isLt)]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    have hacc_eq : accumStats bgList r0Tail acc ((m, w) :: rest) = accumStats bgList r0Tail acc1 rest := rfl
    rcases accumStats_sound bgList r0Tail rest acc1 hok1 hrest with ⟨hok_end, hA1_end, hSg_end⟩
    rw [hacc_eq]
    refine ⟨hok_end, ?_, fun i => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [hA1_end, hA1_step, hst1, hst21]; ring
    · simp only [List.map_cons, List.sum_cons]
      rw [hSg_end i, hSg_step i, hst1]; ring

end RomanoffC45aLB
