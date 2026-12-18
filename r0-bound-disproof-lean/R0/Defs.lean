module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

namespace RomanoffR0Disproof

def romanoffWeight (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)

noncomputable def romanoffTerm (m : ℕ) : ℚ :=
  romanoffWeight m / (orderOf (2 : ZMod m) : ℚ)

def TargetStatement : Prop :=
  ∃ S : Finset ℕ,
    (∀ m ∈ S, 0 < m ∧ Odd m ∧ Squarefree m) ∧
    (193656 : ℚ) / 100000 < ∑ m ∈ S, romanoffTerm m

def SCALE : ℕ := 1000000000000

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]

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

def isGoodPrimeOrd (p t : ℕ) : Bool :=
  2 < p && 0 < t && isPrimeFast p && (powMod 2 t p == 1)

def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isStrictlyInc (b :: rest)

def isDisjointSorted : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs =>
    if a == b then false
    else if a < b then isDisjointSorted as (b :: bs)
    else isDisjointSorted (a :: as) bs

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

def applyTrans (old : Table) (pm2 : ℕ) : Table → List (ℕ × ℕ) → Table
  | cur, [] => cur
  | cur, (src, dst) :: rest =>
    let add := tableGet old src / pm2
    applyTrans old pm2 (tableAddAt cur dst add) rest

def checkTransAux (bt : Table) (t : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (src, dst) :: rest =>
    src < 1024 && dst < 1024 &&
    (tableGet bt dst % tableGet bt src == 0) &&
    (tableGet bt dst % t == 0) &&
    checkTransAux bt t rest

def checkTrans (bt : Table) (t : ℕ) (tr : List (ℕ × ℕ)) : Bool :=
  isStrictlyInc (tr.map Prod.fst) && checkTransAux bt t tr

def runChunk (bt : Table) (st : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Table
  | [] => st
  | (p, _, tr) :: rest => runChunk bt (applyTrans st (p - 2) st tr) rest

def checkChunk (bt : Table) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, t, tr) :: rest =>
    isGoodPrimeOrd p t && checkTrans bt t tr && checkChunk bt rest

def sumDivRow : List ℕ → List ℕ → ℕ
  | L :: Ls, w :: ws => w / L + sumDivRow Ls ws
  | _, _ => 0

def sumDivTable : Table → Table → ℕ
  | b :: bs, s :: ss => sumDivRow b s + sumDivTable bs ss
  | _, _ => 0

def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, b => if b == 0 then a else gcdFuel k b (a % b)

def lcmFast (a b : ℕ) : ℕ :=
  a * b / gcdFuel 24 a b

def sumTopForOrd : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (L, w) :: rest, o => w / lcmFast L o + sumTopForOrd rest o

def evalBSlice (top : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, o) :: rest =>
    sumTopForOrd top o / (p - 2) + evalBSlice top rest

end RomanoffR0Disproof
