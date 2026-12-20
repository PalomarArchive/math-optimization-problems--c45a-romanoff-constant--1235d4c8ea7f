module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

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

/-- Target theorem matching `Challenge.lean` verbatim. -/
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

/-! ### Computational primitives (zero custom inductives) -/

def SCALE : ℕ := 1000000000000

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]

def checkNoSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    if d * d > n then true
    else if n % d == 0 then false
    else checkNoSmallDiv n ds

def isPrimeFast (n : ℕ) : Bool :=
  2 ≤ n && n < 177241 && checkNoSmallDiv n smallPrimes

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux fuel ((base * base) % m) (exp / 2) m acc'

def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else powModAux (e + 1) (a % m) e m 1

/-- Check `p` is an odd prime `< 177241` with EXACT multiplicative order `ord_p(2) = t`. -/
def checkProperDivs (p t : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (if d == 0 || t % d != 0 then true else powMod 2 d p != 1) && checkProperDivs p t d

def isExactPrimeOrd (p t : ℕ) : Bool :=
  2 < p && 0 < t && isPrimeFast p && (powMod 2 t p == 1) && checkProperDivs p t t

def isGoodPrimeOrd (p t : ℕ) : Bool :=
  2 < p && 0 < t && isPrimeFast p && (powMod 2 t p == 1)

/-- Purely structural fuel-bounded exact Euclidean gcd (`Option ℕ`). -/
def gcdExact : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, a, b => if b == 0 then some a else gcdExact k b (a % b)

/-- Purely structural exact lcm (`0` if fuel exhausted). -/
def lcmExact (a b : ℕ) : ℕ :=
  match gcdExact 24 a b with
  | some g => if g == 0 then 0 else a * b / g
  | none => 0

def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isStrictlyInc (b :: rest)

def ellPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 31]

/-- Standard 32x32 nested list representing 1,024 integer DP buckets. -/
abbrev Table := List (List ℕ)

def listAddAt : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, 0, d => (x + d) :: xs
  | x :: xs, c + 1, d => x :: listAddAt xs c d

def tableGet (t : Table) (idx : ℕ) : ℕ :=
  (t.getD (idx / 32) []).getD (idx % 32) 0

def tableAddAtAux : Table → ℕ → ℕ → ℕ → Table
  | [], _, _, _ => []
  | row :: rows, 0, c, d => listAddAt row c d :: rows
  | row :: rows, r + 1, c, d => row :: tableAddAtAux rows r c d

def tableAddAt (t : Table) (idx d : ℕ) : Table :=
  tableAddAtAux t (idx / 32) (idx % 32) d

def tableZero : Table :=
  List.replicate 32 (List.replicate 32 0)

def tableAllPos (t : Table) : Bool :=
  (t.length == 32) && t.all (fun row => (row.length == 32) && row.all (fun v => 0 < v))

/-- Stage 1 lower-bound transition step (floor `/ pm2`). -/
def applyTransLo (old : Table) (pm2 : ℕ) : Table → List (ℕ × ℕ) → Table
  | cur, [] => cur
  | cur, (src, dst) :: rest =>
    let add := tableGet old src / pm2
    applyTransLo old pm2 (tableAddAt cur dst add) rest

/-- Stage 1 upper-bound transition step (ceil `(w + pm2 - 1) / pm2`). -/
def applyTransHi (old : Table) (pm2 : ℕ) : Table → List (ℕ × ℕ) → Table
  | cur, [] => cur
  | cur, (src, dst) :: rest =>
    let add := (tableGet old src + pm2 - 1) / pm2
    applyTransHi old pm2 (tableAddAt cur dst add) rest

/-- Stage 1 exact transition checker: verifies `lcmExact bt[src] t == bt[dst]`. -/
def checkTransExactAux (bt : Table) (t : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (src, dst) :: rest =>
    src < 1024 && dst < 1024 &&
    (lcmExact (tableGet bt src) t == tableGet bt dst) &&
    checkTransExactAux bt t rest

def checkTransExact (bt : Table) (t : ℕ) (tr : List (ℕ × ℕ)) : Bool :=
  isStrictlyInc (tr.map Prod.fst) && checkTransExactAux bt t tr

/-- Stage 2 lower-bound transition checker (`bt[src] | bt[dst]` and `t | bt[dst]`). -/
def checkTransDivAux (bt : Table) (t : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (src, dst) :: rest =>
    src < 1024 && dst < 1024 &&
    (tableGet bt dst % tableGet bt src == 0) &&
    (tableGet bt dst % t == 0) &&
    checkTransDivAux bt t rest

def checkTransDiv (bt : Table) (t : ℕ) (tr : List (ℕ × ℕ)) : Bool :=
  isStrictlyInc (tr.map Prod.fst) && checkTransDivAux bt t tr

def runChunkLo (bt : Table) (st : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Table
  | [] => st
  | (p, _, tr) :: rest => runChunkLo bt (applyTransLo st (p - 2) st tr) rest

def runChunkHi (bt : Table) (st : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Table
  | [] => st
  | (p, _, tr) :: rest => runChunkHi bt (applyTransHi st (p - 2) st tr) rest

def checkChunkExact (bt : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, t, tr) :: rest =>
    isExactPrimeOrd p t && !(ellPrimes.contains p) &&
    checkTransExact bt t tr && checkChunkExact bt rest

def checkChunkDiv (bt : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, t, tr) :: rest =>
    isGoodPrimeOrd p t && ellPrimes.contains p &&
    checkTransDiv bt t tr && checkChunkDiv bt rest

def sumDivRow : List ℕ → List ℕ → ℕ
  | L :: Ls, w :: ws => w / L + sumDivRow Ls ws
  | _, _ => 0

def sumDivTable : Table → Table → ℕ
  | b :: bs, s :: ss => sumDivRow b s + sumDivTable bs ss
  | _, _ => 0

/-- Exact ceiling sum for divisor `g | 120` over all buckets with `gcd(L, 120) = g`. -/
def gcd120 (L : ℕ) : ℕ :=
  match gcdExact 24 L 120 with
  | some g => g
  | none => 0

def sumBgRow (g : ℕ) : List ℕ → List ℕ → ℕ
  | L :: Ls, w :: ws =>
    let term := if gcd120 L == g then (w * g + L - 1) / L else 0
    term + sumBgRow g Ls ws
  | _, _ => 0

def sumBgTable (g : ℕ) : Table → Table → ℕ
  | b :: bs, s :: ss => sumBgRow g b s + sumBgTable g bs ss
  | _, _ => 0

/-! ### 120-bit Mask & Shift-Orbit Primitives -/

def POW2_120 : ℕ := 2 ^ 120

/-- 30-bit chunked bitwise OR avoiding 120-bit kernel `Nat.bitwise` recursion depth. -/
def lor120 (a b : ℕ) : ℕ :=
  let p30 := 2 ^ 30
  let a0 := a % p30; let b0 := b % p30
  let a1 := (a / p30) % p30; let b1 := (b / p30) % p30
  let a2 := (a / (p30 * p30)) % p30; let b2 := (b / (p30 * p30)) % p30
  let a3 := a / (p30 * p30 * p30); let b3 := b / (p30 * p30 * p30)
  (a0 ||| b0) + ((a1 ||| b1) + ((a2 ||| b2) + (a3 ||| b3) * p30) * p30) * p30

/-- Cyclic right-rotation of a 120-bit mask by `s (mod 120)` using pure GMP arithmetic:
bit `c` of `rotMask s m` equals bit `(c + s) % 120` of `m`. -/
def rotMask (s m : ℕ) : ℕ :=
  let m' := m % POW2_120
  let s' := s % 120
  if s' == 0 then m'
  else m' / (2 ^ s') + (m' % (2 ^ s')) * (2 ^ (120 - s'))

/-- Depth-7 divide-and-conquer construction of the 120-bit mask with bit `c` set iff `c % o = r`. -/
def primeMaskPow2 (o r lo : ℕ) : ℕ → ℕ
  | 0 => if lo < 120 && lo % o == r then 2 ^ lo else 0
  | k + 1 => primeMaskPow2 o r lo k + primeMaskPow2 o r (lo + 2 ^ k) k

/-- 120-bit mask with bit `c` set iff `c % o = r` (for `c < 120`). -/
def primeMask (o r : ℕ) : ℕ := primeMaskPow2 o r 0 7

/-- Strict kernel forcing helpers preventing call-by-name thunk duplication in `isDefEq`. -/
def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

/-- Structurally recursive balanced-tree count of good bits `c = q * g` (`q < n`, `sh = 2^g`),
using pure `Nat` kernel primitives with zero typeclass projections and zero `2^base` at leaves. -/
def sumStrideAux (sh : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _, _, 0 => 0
  | _, m, 1 => Nat.sub 1 (Nat.mod m 2)
  | _, m, 2 => Nat.add (Nat.sub 1 (Nat.mod m 2)) (Nat.sub 1 (Nat.mod (Nat.div m sh) 2))
  | fuel + 1, m, n =>
    let q := Nat.div n 2
    Nat.add (sumStrideAux sh fuel m q) (sumStrideAux sh fuel (Nat.div m (Nat.pow sh q)) (Nat.sub n q))

/-- Structurally recursive balanced-tree sum of squared residue counts for `r < k` (`sh = 2^g`, `n = 120/g`),
with strict `forceNat` so `c * c` never evaluates `sumStrideAux` twice. -/
def sqDivAux (sh n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _, _, 0 => 0
  | _, m, 1 => forceNat (sumStrideAux sh 7 m n) (fun c => Nat.mul c c)
  | fuel + 1, m, k =>
    let h := Nat.div k 2
    Nat.add (sqDivAux sh n fuel m h) (sqDivAux sh n fuel (Nat.div m (Nat.pow 2 h)) (Nat.sub k h))

def goodCountMask (m : ℕ) : ℕ := sumStrideAux 2 7 m 120

def sqSumMask (m g : ℕ) : ℕ :=
  match g with
  | 1 => forceNat (goodCountMask m) (fun a => Nat.mul a a)
  | 2 => sqDivAux 4 60 7 m 2
  | 3 => sqDivAux 8 40 7 m 3
  | 4 => sqDivAux 16 30 7 m 4
  | 5 => sqDivAux 32 24 7 m 5
  | 6 => sqDivAux 64 20 7 m 6
  | 8 => sqDivAux 256 15 7 m 8
  | 10 => sqDivAux 1024 12 7 m 10
  | 12 => sqDivAux 4096 10 7 m 12
  | 15 => sqDivAux 32768 8 7 m 15
  | 20 => sqDivAux 1048576 6 7 m 20
  | 24 => sqDivAux 16777216 5 7 m 24
  | 30 => sqDivAux 1073741824 4 7 m 30
  | 40 => sqDivAux 1099511627776 3 7 m 40
  | 60 => sqDivAux 1152921504606846976 2 7 m 60
  | 120 => goodCountMask m
  | _ => 0

def listDivs120 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120]

def dotList : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def jFromStats (bgList : List ℕ) (r0Tail a1 : ℕ) (sgs : List ℕ) : ℕ :=
  if a1 == 0 then 1
  else
    let num := 27176 * (dotList bgList sgs + 60 * r0Tail * a1)
    let j := 1 + num / (a1 * 100000 * SCALE)
    if j == 0 then 1 else j

def statsOfMask (bgList : List ℕ) (r0Tail m : ℕ) : ℕ × ℕ × List ℕ :=
  let a1 := goodCountMask m
  let sgs := listDivs120.map (sqSumMask m)
  (jFromStats bgList r0Tail a1 sgs, a1, sgs)

def jOfMask (bgList : List ℕ) (r0Tail m : ℕ) : ℕ :=
  (statsOfMask bgList r0Tail m).1

/-- Verify one orbit-step transition list for prime `(p, o)`:
each entry in `srcList` is `(srcMask, srcWeight, targets)` where `targets` has length `o + 1`:
entry `0` is for `none` (weight `p - o`, mask `0`) and entry `r + 1` is for `some r` (weight `1`, mask `primeMask o r`).
Each target is `(dstIdx, shift)`. -/
def checkTargetsAux (dstMasks : Table) (srcM o : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, (dst, sh) :: rest =>
    dst < 1024 && (rotMask sh srcM == tableGet dstMasks dst) &&
    checkTargetsAux dstMasks srcM o 1 rest
  | idx + 1, (dst, sh) :: rest =>
    dst < 1024 && (rotMask sh (lor120 srcM (primeMask o idx)) == tableGet dstMasks dst) &&
    checkTargetsAux dstMasks srcM o (idx + 2) rest
  | idx, [] => idx == o + 1

def checkOrbitStep (dstMasks : Table) (o : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (srcM, _, tgts) :: rest =>
    (srcM < POW2_120) &&
    checkTargetsAux dstMasks srcM o 0 tgts &&
    checkOrbitStep dstMasks o rest

def accumTargetsAux (p o srcW : ℕ) : ℕ → Table → List (ℕ × ℕ) → Table
  | _, acc, [] => acc
  | 0, acc, (dst, _) :: rest =>
    accumTargetsAux p o srcW 1 (tableAddAt acc dst (srcW * (p - o))) rest
  | idx + 1, acc, (dst, _) :: rest =>
    accumTargetsAux p o srcW (idx + 2) (tableAddAt acc dst srcW) rest

def accumOrbitStep (p o : ℕ) : Table → List (ℕ × ℕ × List (ℕ × ℕ)) → Table
  | acc, [] => acc
  | acc, (_, srcW, tgts) :: rest =>
    accumOrbitStep p o (accumTargetsAux p o srcW 0 acc tgts) rest

end RomanoffC45aLB
