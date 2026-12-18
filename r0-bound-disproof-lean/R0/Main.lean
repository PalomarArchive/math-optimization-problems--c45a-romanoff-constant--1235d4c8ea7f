module

public import R0.Theory
public import R0.APrimes
public import R0.VerifyA0
public import R0.VerifyA1
public import R0.VerifyA2
public import R0.VerifyA3
public import R0.TopStates
public import R0.VerifyB0
public import R0.VerifyB1
public import R0.VerifyB2
public import R0.VerifyB3
public import R0.VerifyB4
public import R0.VerifyB5
public import R0.VerifyB6
public import R0.VerifyB7

@[expose] public section

namespace RomanoffR0Disproof

def allChunkB : List (ℕ × ℕ) :=
  chunkB0 ++ chunkB1 ++ chunkB2 ++ chunkB3 ++ chunkB4 ++ chunkB5 ++ chunkB6 ++ chunkB7

theorem bucketTable_allPos : tableAllPos bucketTable = true := by decide

theorem bucketTable_get0 : tableGet bucketTable 0 = 1 := by rfl

theorem runChunk_append (bt st : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      runChunk bt st (l₁ ++ l₂) = runChunk bt (runChunk bt st l₁) l₂
  | [], _ => rfl
  | (_, _, _) :: xs, l₂ => runChunk_append bt _ xs l₂

theorem checkChunk_append (bt : Table) :
    ∀ (l₁ l₂ : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkChunk bt (l₁ ++ l₂) = (checkChunk bt l₁ && checkChunk bt l₂)
  | [], _ => by simp [checkChunk]
  | (_, _, _) :: xs, l₂ => by
    simp only [List.cons_append, checkChunk, checkChunk_append bt xs l₂, Bool.and_assoc]

theorem runAllA_eq : runChunk bucketTable initState allChunkA = stateA3 := by
  unfold allChunkA
  rw [runChunk_append, runChunk_append, runChunk_append]
  rw [stateA0_eq, stateA1_eq, stateA2_eq, stateA3_eq]

theorem checkAllA_ok : checkChunk bucketTable allChunkA = true := by
  unfold allChunkA
  rw [checkChunk_append, checkChunk_append, checkChunk_append]
  rw [checkChunkA0_ok, checkChunkA1_ok, checkChunkA2_ok, checkChunkA3_ok]
  rfl

theorem checkAllB_ok : allChunkB.all (fun po => isGoodPrimeOrd po.1 po.2) = true := by
  unfold allChunkB
  simp only [List.all_append, checkBSlice0_ok, checkBSlice1_ok, checkBSlice2_ok, checkBSlice3_ok,
    checkBSlice4_ok, checkBSlice5_ok, checkBSlice6_ok, checkBSlice7_ok, Bool.and_self]

theorem evalAllB_eq : evalBSlice topPairs allChunkB = 2339754717 := by
  unfold allChunkB
  simp only [evalBSlice_append, evalBSlice0_eq, evalBSlice1_eq, evalBSlice2_eq, evalBSlice3_eq,
    evalBSlice4_eq, evalBSlice5_eq, evalBSlice6_eq, evalBSlice7_eq]

theorem allB_inc : isStrictlyInc (allChunkB.map Prod.fst) = true := by
  unfold allChunkB
  have hlast1 : ((chunkB0 ++ chunkB1).map Prod.fst).getLast? = some 3323 :=
    map_append_getLast?_some Prod.fst chunkB0 chunkB1 chunkB1_last?
  have hinc1 : isStrictlyInc ((chunkB0 ++ chunkB1).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt incBSlice0_ok incBSlice1_ok chunkB0_last? chunkB1_head? (by decide)
  have hlast2 : (((chunkB0 ++ chunkB1) ++ chunkB2).map Prod.fst).getLast? = some 4871 :=
    map_append_getLast?_some Prod.fst (chunkB0 ++ chunkB1) chunkB2 chunkB2_last?
  have hinc2 : isStrictlyInc (((chunkB0 ++ chunkB1) ++ chunkB2).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc1 incBSlice2_ok hlast1 chunkB2_head? (by decide)
  have hlast3 : ((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3).map Prod.fst).getLast? = some 6397 :=
    map_append_getLast?_some Prod.fst ((chunkB0 ++ chunkB1) ++ chunkB2) chunkB3 chunkB3_last?
  have hinc3 : isStrictlyInc ((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc2 incBSlice3_ok hlast2 chunkB3_head? (by decide)
  have hlast4 : (((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4).map Prod.fst).getLast? = some 8521 :=
    map_append_getLast?_some Prod.fst (((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) chunkB4 chunkB4_last?
  have hinc4 : isStrictlyInc (((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc3 incBSlice4_ok hlast3 chunkB4_head? (by decide)
  have hlast5 : ((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5).map Prod.fst).getLast? = some 12517 :=
    map_append_getLast?_some Prod.fst ((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) chunkB5 chunkB5_last?
  have hinc5 : isStrictlyInc ((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc4 incBSlice5_ok hlast4 chunkB5_head? (by decide)
  have hlast6 : (((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) ++ chunkB6).map Prod.fst).getLast? = some 21481 :=
    map_append_getLast?_some Prod.fst (((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) chunkB6 chunkB6_last?
  have hinc6 : isStrictlyInc (((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) ++ chunkB6).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc5 incBSlice6_ok hlast5 chunkB6_head? (by decide)
  have hlast7 : ((((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) ++ chunkB6) ++ chunkB7).map Prod.fst).getLast? = some 174877 :=
    map_append_getLast?_some Prod.fst ((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) ++ chunkB6) chunkB7 chunkB7_last?
  have hinc7 : isStrictlyInc ((((((((chunkB0 ++ chunkB1) ++ chunkB2) ++ chunkB3) ++ chunkB4) ++ chunkB5) ++ chunkB6) ++ chunkB7).map Prod.fst) = true := by
    rw [List.map_append]
    exact isStrictlyInc_append_opt hinc6 incBSlice7_ok hlast6 chunkB7_head? (by decide)
  exact hinc7

theorem allA_B_disj : List.Disjoint allAPrimes (allChunkB.map Prod.fst) := by
  intro x hxA hxB
  unfold allChunkB at hxB
  simp only [List.map_append, List.mem_append] at hxB
  rcases hxB with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact disjBSlice0_ok hxA h0
  · exact disjBSlice1_ok hxA h1
  · exact disjBSlice2_ok hxA h2
  · exact disjBSlice3_ok hxA h3
  · exact disjBSlice4_ok hxA h4
  · exact disjBSlice5_ok hxA h5
  · exact disjBSlice6_ok hxA h6
  · exact disjBSlice7_ok hxA h7

theorem main_theorem : TargetStatement := by
  have hst0 : ValidState ∅ bucketTable initState := initState_valid bucketTable_get0
  have hA_nodup : (allChunkA.map Prod.fst).Nodup := by
    rw [allAPrimes_eq]; exact isStrictlyInc_nodup allA_inc
  have hstA : ValidState (∅ ∪ (allChunkA.map Prod.fst).toFinset) bucketTable stateA3 := by
    rw [← runAllA_eq]
    exact runChunk_valid allChunkA ∅ initState hst0 checkAllA_ok hA_nodup (fun _ _ => by simp)
  have hdisjAB : ∀ q ∈ allChunkB.map Prod.fst, q ∉ (∅ ∪ (allChunkA.map Prod.fst).toFinset) := by
    intro q hq hmem
    simp only [Finset.empty_union, List.mem_toFinset, allAPrimes_eq] at hmem
    exact allA_B_disj hmem hq
  refine target_of_A_and_B bucketTable_allPos hstA (isStrictlyInc_nodup topIdxs_inc)
    topIdxs_lt checkAllB_ok (isStrictlyInc_nodup allB_inc) hdisjAB ?_
  rw [topPairs_eq, sumDivA_eq, evalAllB_eq]
  decide

end RomanoffR0Disproof
