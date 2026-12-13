import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 63a:6. Abaye separates kakvata from two forbidden birds while the western report treats kakvata as prohibited.
MODEL: Consider a lot of the three named kinds only. Test that the lot contains no forbidden item for that view. Assume no mixture cancellation. The western comparison concerns kakvata, taking prohibition of the others as shared.
-/
namespace Talmud.KakvataRegionalConflict
open Catalog

def test (v : Person) (r : Prop) (x y z : Nat) := v=«abaye» ∧ (x+y=0 ∧ (r → z=0))

theorem criterion (x y z : Nat) :
    test «abaye» False x y z ∧ ¬test «abaye» True x y z ↔ x=0 ∧ y=0 ∧ 0<z := by
  simp [test] at * <;> grind

theorem boundary (x y z k : Nat) (h : test «abaye» False x y z) :
    test «abaye» True x y (z-k) ↔ z≤k := by
  simp [test] at * <;> omega

end Talmud.KakvataRegionalConflict
