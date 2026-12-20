module

public import C45a.Defs
public import C45a.Theory
public import C45a.OrbitsTheory
public import C45a.OrbitBridge
public import C45a.Buckets
public import C45a.VerifyS1_0
public import C45a.VerifyS1_1
public import C45a.VerifyS1_2
public import C45a.VerifyS2
public import C45a.OrbitStep6
public import C45a.OrbitEval1

@[expose] public section

namespace RomanoffC45aLB

def allChunkS1 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  chunkS1_0 ++ chunkS1_1 ++ chunkS1_2

def allS1Primes : List ℕ :=
  ((([19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 223, 229, 233] ++
  [239, 241, 251, 257, 263, 271, 277, 281, 283, 307, 311, 313, 331, 337, 353, 359, 397, 431, 433, 439, 457, 499, 571, 577, 593, 601, 617, 631, 641, 673, 683, 727, 881, 911, 919, 937, 953, 1013, 1103, 1163]) ++
  ([1217, 1249, 1289, 1321, 1429, 1433, 1613, 1657, 1753, 1777, 1801, 2089, 2113, 2143, 2351, 2593, 2657, 2687, 2731, 2833, 2857, 2971, 3121, 3191, 3361, 3391, 4051, 4057, 4177, 4513, 5153, 5419, 5581, 6361, 6529, 6553, 6679, 8101, 8191, 8681] ++
  [9719, 10169, 11119, 11447, 11471, 13367, 14449, 14951, 18121, 20231, 20857, 21841, 23279, 23311, 26317, 29191, 30269, 32377, 37171, 38737, 39551, 43691, 49477, 54001, 55871, 61681, 65537, 65993, 69431, 71119, 73471, 78233, 86113, 86171, 87211, 92737, 100801, 101653, 106681, 121369])) ++
  [122921, 131071, 135433, 148961, 150287, 152041, 153649, 155377, 165799, 174763])

theorem allS1Primes_eq : allChunkS1.map Prod.fst = allS1Primes := by
  unfold allChunkS1
  rw [List.map_append, List.map_append, primesS1_0_eq, primesS1_1_eq, primesS1_2_eq]
  rfl

theorem allS1Primes_inc : isStrictlyInc allS1Primes = true := by decide

theorem checkAllS1_ok : checkChunkExact bucketTable allChunkS1 = true := by
  unfold allChunkS1
  rw [checkChunkExact_append, checkChunkExact_append,
      checkChunkS1_0_ok, checkChunkS1_1_ok, checkChunkS1_2_ok]
  rfl

theorem runAllS1Lo_eq : runChunkLo bucketTable initState allChunkS1 = stateCopLo_2 := by
  unfold allChunkS1
  rw [runChunkLo_append, runChunkLo_append, stateCopLo_0_eq, stateCopLo_1_eq, stateCopLo_2_eq]

theorem runAllS1Hi_eq : runChunkHi bucketTable initState allChunkS1 = stateCopHi_2 := by
  unfold allChunkS1
  rw [runChunkHi_append, runChunkHi_append, stateCopHi_0_eq, stateCopHi_1_eq, stateCopHi_2_eq]

theorem chunkS2_primes_eq : chunkS2.map Prod.fst = ellPrimes := by rfl

theorem chunkS2_nodup : (chunkS2.map Prod.fst).Nodup := by
  rw [chunkS2_primes_eq]; decide

theorem main_theorem : TargetStatement := by
  intro d C0 Btrue hC0 hKP_all hMom
  -- Stage 1 + Stage 2 finite-set extraction
  have hst0 : ValidState2 ∅ bucketTable initState initState := initState_valid2 bucketTable_get0
  have hS1_nd : (allChunkS1.map Prod.fst).Nodup := by
    rw [allS1Primes_eq]; exact isStrictlyInc_nodup allS1Primes_inc
  rcases runChunk2_valid bucketTable_allPos allChunkS1 ∅ initState initState
      hst0 checkAllS1_ok hS1_nd (fun _ _ => by simp) with ⟨hst1, hS1_notell⟩
  rw [runAllS1Lo_eq, runAllS1Hi_eq] at hst1
  have hP1_ell : ∀ q ∈ (∅ ∪ (allChunkS1.map Prod.fst).toFinset), q ∉ ellPrimes := by
    intro q hq
    simp only [Finset.empty_union, List.mem_toFinset] at hq
    exact hS1_notell q hq
  have hdisj2 : ∀ p ∈ chunkS2.map Prod.fst, p ∉ (∅ ∪ (allChunkS1.map Prod.fst).toFinset) := by
    intro p hp hmem
    rw [chunkS2_primes_eq] at hp
    exact hP1_ell p hmem hp
  rcases stage1_stage2_extract bucketTable_allPos hP1_ell hst1 checkChunkS2_ok
      chunkS2_nodup hdisj2 stateAllLo_eq with
    ⟨S_cop, S_all, hsub, hodd, hcop, hncop, hBg_hi, hR0_lo⟩
  -- Specialize KP06 / R0 hypothesis to (S_cop, S_all)
  rcases hKP_all S_cop S_all hsub hodd hcop hncop with ⟨hBcop_le, hKP_raw⟩
  let Bcop : Fin 16 → ℝ := fun i =>
    ∑ m ∈ S_cop.filter (fun m => Nat.gcd (orderOf (2 : ZMod m)) PER = div120 i),
      ((romanoffWeight m : ℝ) * (div120 i : ℝ) / (orderOf (2 : ZMod m) : ℝ))
  let Bhi : Fin 16 → ℝ := fun i => ((bgList.getD i.val 0 : ℕ) : ℝ) / (SCALE : ℝ)
  let R0lo : ℝ := (r0LoNum : ℝ) / (SCALE : ℝ)
  have hBcop_nonneg : ∀ i : Fin 16, 0 ≤ Bcop i := by
    intro i
    apply Finset.sum_nonneg; intro m hm
    have hm_all := hsub (Finset.mem_filter.mp hm).1
    have hpos : (0 : ℚ) ≤ romanoffWeight m := by
      unfold romanoffWeight
      apply Finset.prod_nonneg; intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hodd_m := (hodd m hm_all).2.1
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2
        have h2dvd := Nat.dvd_of_mem_primeFactors hp
        exact Nat.not_even_iff_odd.mpr hodd_m (even_iff_two_dvd.mpr h2dvd)
      have hp3 : (3 : ℚ) ≤ (p : ℚ) := by
        have := hp_prime.two_le; exact_mod_cast (by omega : 3 ≤ p)
      have hden : (0 : ℚ) < (p : ℚ) - 2 := by linarith
      exact div_nonneg (by norm_num) (le_of_lt hden)
    have hpos_r : (0 : ℝ) ≤ (romanoffWeight m : ℝ) := by exact_mod_cast hpos
    positivity
  have hBcop_hi : ∀ i : Fin 16, Bcop i ≤ Bhi i := by
    intro i
    have h := hBg_hi i
    rw [sumBg_eq i] at h
    exact h
  have hR0_lo' : R0lo ≤ ∑ m ∈ S_all, (romanoffTerm m : ℝ) := by
    simpa only [R0lo, sumDivAll_eq] using hR0_lo
  have hKP : ∑ i : Fin 16, (Btrue i - Bcop i) / (div120 i : ℝ) + R0lo ≤ (193780 : ℝ) / 100000 := by
    linarith
  -- Choose exact shift-invariant per-class parameter j(k) = jOfMask bgList r0TailNum (maskOfFin k)
  let j : Fin L_MOD → ℕ := fun k => jOfMask bgList r0TailNum (maskOfFin k)
  have hj : ∀ k, 1 ≤ j k := fun k => jOfMask_ge_one bgList r0TailNum (maskOfFin k)
  have hMom_j := hMom j hj
  -- Collapse Fin L_MOD sums via the 7-prime shift-orbit tree + 822-orbit stats accumulator
  rcases accumStats_sound bgList r0TailNum finalPairs initStatsAcc initStatsAcc_ok chkBnd_finalPairs with
    ⟨_, hA1_acc, hSg_acc⟩
  rw [acc_finalPairs, statsA1Sum_init, zero_add] at hA1_acc
  have hA1_sum : ∑ k : Fin L_MOD, (2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) =
      statsA1Sum finalStatsAcc := by
    let F1 : ℕ → ℝ := fun m => (2 / ((jOfMask bgList r0TailNum m : ℝ) + 1)) * (goodCountMask m : ℝ)
    have hF1_inv : ShiftInvariant F1 := by
      intro s m
      simp only [F1, jOfMask_rotMask, goodCountMask_rotMask]
    have hcongr : ∑ k : Fin L_MOD, (2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) =
        ∑ k : Fin L_MOD, F1 (maskOfFin k) := by
      apply Finset.sum_congr rfl; intro k _
      simp only [F1, j, goodCount_eq_mask]
    rw [hcongr, sum_fin_L_MOD_eq_finalTable hF1_inv, tableWeightedSum_eq_pairs checkFinalPairs_ok F1]
    exact hA1_acc.symm
  have hSg_sum : ∀ i : Fin 16,
      ∑ k : Fin L_MOD, (1 / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ) =
        statsSgSum finalStatsAcc i := by
    intro i
    let Fi : ℕ → ℝ := fun m =>
      (1 / ((jOfMask bgList r0TailNum m : ℝ) * ((jOfMask bgList r0TailNum m : ℝ) + 1))) *
        (sqSumMask m (div120 i) : ℝ)
    have hFi_inv : ShiftInvariant Fi := by
      intro s m
      have hg : 0 < div120 i ∧ div120 i ∣ 120 := by fin_cases i <;> exact ⟨by decide, by decide⟩
      simp only [Fi, jOfMask_rotMask, sqSumMask_rotMask s m (div120 i) hg.1 hg.2]
    have hcongr : ∑ k : Fin L_MOD, (1 / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ) =
        ∑ k : Fin L_MOD, Fi (maskOfFin k) := by
      apply Finset.sum_congr rfl; intro k _
      simp only [Fi, j, sqSum_eq_mask]
    rw [hcongr, sum_fin_L_MOD_eq_finalTable hFi_inv, tableWeightedSum_eq_pairs checkFinalPairs_ok Fi]
    have hacc_i := hSg_acc i
    rw [acc_finalPairs, statsSgSum_init, zero_add] at hacc_i
    exact hacc_i.symm
  -- Lift rational constants and inequalities to ℝ
  have hPell_cast : (P_ELL_Q : ℝ) = P_ELL := by unfold P_ELL_Q P_ELL; push_cast; rfl
  have hkap_cast : (kapHiQ : ℝ) =
      ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000)) := by
    unfold kapHiQ; rw [← hPell_cast]; push_cast; rfl
  have hnu_cast : (nuLoQ : ℝ) =
      ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * ((6931471808 : ℝ) / 10000000000)) := by
    unfold nuLoQ; push_cast; rfl
  have hM_nonneg : (0 : ℝ) ≤ (M_Q : ℝ) := by exact_mod_cast hM_nonneg_Q
  have hM_dom : ∀ i : Fin 16,
      let kap_hi : ℝ := ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000))
      (div120 i : ℝ) * (∑ k : Fin L_MOD,
        (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ)) ≤ (M_Q : ℝ) := by
    intro i
    dsimp only
    have hsum_eq : ∑ k : Fin L_MOD,
        (8 * (kapHiQ : ℝ) / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ) =
        8 * (kapHiQ : ℝ) * statsSgSum finalStatsAcc i := by
      rw [← hSg_sum i, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [← hkap_cast, hsum_eq, ← statsSgSumQ_cast]
    have hq := hM_dom_Q i
    exact_mod_cast hq
  have hFinal :
      let kap_hi : ℝ := ((66016181585 : ℝ) / 100000000000) * P_ELL / ((PER : ℝ) * ((6931471803 : ℝ) / 10000000000))
      let nu_lo : ℝ := ((L_MOD : ℝ) / (PHI_L : ℝ)) / ((PER : ℝ) * ((6931471808 : ℝ) / 10000000000))
      (10834 : ℝ) / 100000 ≤
        (1 / (L_MOD : ℝ)) *
          ((∑ k : Fin L_MOD,
              ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
               (8 * kap_hi / ((j k : ℝ) * ((j k : ℝ) + 1))) *
                 ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ))) -
           (M_Q : ℝ) * ((193780 : ℝ) / 100000 - R0lo)) * nu_lo := by
    dsimp only
    have hbig : ∑ k : Fin L_MOD,
        ((2 / ((j k : ℝ) + 1)) * (goodCount k : ℝ) -
         (8 * (kapHiQ : ℝ) / ((j k : ℝ) * ((j k : ℝ) + 1))) *
           ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ)) =
        statsA1Sum finalStatsAcc -
        8 * (kapHiQ : ℝ) * ∑ i : Fin 16, Bhi i * statsSgSum finalStatsAcc i := by
      rw [Finset.sum_sub_distrib, hA1_sum]
      apply congrArg (statsA1Sum finalStatsAcc - ·)
      have hswap : ∑ k : Fin L_MOD,
          (8 * (kapHiQ : ℝ) / ((j k : ℝ) * ((j k : ℝ) + 1))) *
            ∑ i : Fin 16, Bhi i * (sqSum k (div120 i) : ℝ) =
          ∑ i : Fin 16, Bhi i * (8 * (kapHiQ : ℝ) *
            ∑ k : Fin L_MOD, (1 / ((j k : ℝ) * ((j k : ℝ) + 1))) * (sqSum k (div120 i) : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [hSg_sum i]; ring
    rw [← hkap_cast, ← hnu_cast, hbig, ← statsA1SumQ_cast]
    have hbg_eq : ∑ i : Fin 16, Bhi i * statsSgSum finalStatsAcc i =
        ((∑ i : Fin 16, ((bgList.getD i.val 0 : ℚ) / (SCALE : ℚ)) * statsSgSumQ finalStatsAcc i : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [← statsSgSumQ_cast]
      simp only [Bhi]; push_cast; rfl
    rw [hbg_eq]
    have hq := hFinal_Q
    have hr : (((10834 : ℚ) / 100000 : ℚ) : ℝ) ≤
        ((((1 / (L_MOD : ℚ)) *
          ((statsA1SumQ finalStatsAcc -
            8 * kapHiQ * ∑ i : Fin 16, ((bgList.getD i.val 0 : ℚ) / (SCALE : ℚ)) * statsSgSumQ finalStatsAcc i) -
           M_Q * ((193780 : ℚ) / 100000 - (r0LoNum : ℚ) / (SCALE : ℚ))) * nuLoQ : ℚ)) : ℝ) := by
      exact_mod_cast hq
    simpa only [R0lo, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
                Rat.cast_one] using hr
  exact final_analytic_step hj hC0 hBcop_nonneg hBcop_le hBcop_hi hKP hMom_j hM_nonneg hM_dom hFinal

end RomanoffC45aLB
