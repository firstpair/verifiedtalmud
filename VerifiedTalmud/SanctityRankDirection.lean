import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 11b:5. Rav Ashi and Rav Aha son of Rava transmit the same directional reading through different authorities.
MODEL: Use ordinal levels of sanctity for the strictly higher and lower cases. Exclude equality from this inference and consider each comparison independently.
-/
namespace Talmud.SanctityRankDirection
open Catalog

def test (v w : Person) (x y : Nat) := v=«rav-ashi» ∧ w=«rav-aha-b-rava» ∧ (x<y)

theorem criterion (x y z : Nat) (h : test «rav-ashi» «rav-aha-b-rava» x y) (q : test «rav-ashi» «rav-aha-b-rava» y z) :
    test «rav-ashi» «rav-aha-b-rava» x z ∧ ¬test «rav-ashi» «rav-aha-b-rava» z x ∧ x+2≤z := by
  simp [test,«rav-ashi»,«rav-aha-b-rava»] at * <;> grind

theorem boundary (x y z : Nat) (h : test «rav-ashi» «rav-aha-b-rava» x z) :
    test «rav-ashi» «rav-aha-b-rava» x y ∨ test «rav-ashi» «rav-aha-b-rava» y z := by
  simp [test,«rav-ashi»,«rav-aha-b-rava»] at * <;> grind

end Talmud.SanctityRankDirection
