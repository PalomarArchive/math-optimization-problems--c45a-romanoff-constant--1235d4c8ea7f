module

public import C45a.Defs
public import C45a.Main

@[expose] public section

/-!
Main entry point proving `RomanoffC45aLB.TargetStatement` without importing `Challenge.lean`.
-/

/-- Certified lower bound `d >= 10834 / 100000 = 0.10834` on Romanoff's constant (`C_45a`),
strictly improving the live baseline `0.107648` without relying on Pintz (2006) Lemma 2''. -/
theorem solution : RomanoffC45aLB.TargetStatement :=
  RomanoffC45aLB.main_theorem
