import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 77b:4. Rav Ashi leaves open whether to include the quantity needed to hold the substance as well as the working amount.
MODEL: Compare the two proposed thresholds in common units. No choice between them.
-/
namespace Talmud.HoldingAllowance
open Catalog

def test (v : Person) (working grip carried : Nat) (includeGrip : Prop) := v=«rav-ashi» ∧ working≤carried ∧ (includeGrip → working+grip≤carried)

theorem criterion (w g c : Nat) :
    test «rav-ashi» w g c False ∧ ¬test «rav-ashi» w g c True ↔ w≤c ∧ c-w<g := by
  simp [test] at * <;> grind

theorem boundary (w g : Nat) :
    test «rav-ashi» w g w True ↔ g=0 := by
  simp [test] at * <;> grind

end Talmud.HoldingAllowance
