import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 40a:1. Rav Pappa gives the red cow and skin afflictions as examples of seven indispensable placements.
MODEL: Count distinct fulfilled positions only. Test completeness of both independent groups.
-/
namespace Talmud.SevenPlacementLoss
open Catalog

def test (v : Person) (cow affliction : Nat) := v=«rav-pappa» ∧ cow=7 ∧ affliction=7

theorem pooled (c a : Nat) (h : c≤7) (k : a≤7) :
    test «rav-pappa» c a ↔ c+a≥14 := by
  simp [test] at * <;> omega

theorem short (c a : Nat) (t : c+a=13) :
    (test «rav-pappa» (c+1) a ↔ c=6) ∧ (test «rav-pappa» c (a+1) ↔ a=6) := by
  simp [test] at * <;> omega

end Talmud.SevenPlacementLoss
