import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:4:5. Jonah from Bostra articulates the inside or outside question for the partition cubit. The replies cite forty and twenty cubits.
MODEL: Treat the one cubit as included in exactly one quoted longitudinal measure. Compare clear lengths without deciding which assignment is correct.
-/
namespace Talmud.PartitionCubitLedger
open Catalog

def test (v : Person) (inside : Prop) (outer inner : Nat) := v=«rebbi-jonah-from-bostra» ∧ (inside ∧ outer=40 ∧ inner+1=20 ∨ ¬inside ∧ outer+1=40 ∧ inner=20)

theorem criterion (i : Prop) (a b : Nat) (_h : test «rebbi-jonah-from-bostra» i a b) :
    a+b=59 ∧ (i ↔ b<20) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (_h : test «rebbi-jonah-from-bostra» True a b) (_k : test «rebbi-jonah-from-bostra» False c d) :
    a=c+1 ∧ d=b+1 ∧ (a-b)=(c-d)+2 := by
  simp [test] at * <;> grind

end Talmud.PartitionCubitLedger
