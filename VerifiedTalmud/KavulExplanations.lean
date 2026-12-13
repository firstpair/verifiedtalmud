import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54a:3-4. Huna invokes wealth leading to a lack of labor and Naḥman bar Isaac invokes unproductive ground.
MODEL: Compare the two explanations for disappointing output. Wealth alone supplies no inference of idleness outside the account.
-/
namespace Talmud.KavulExplanations
open Catalog

def test (v : Person) (wealth idle poorSoil : Prop) := v=«rav-huna» ∧ wealth ∧ idle ∨ v=«rav-nahman-b-yitzhak» ∧ poorSoil

theorem criterion (w i s : Prop) :
    test «rav-nahman-b-yitzhak» w i s ∧ ¬test «rav-huna» w i s ↔ s ∧ (¬w ∨ ¬i) := by
  simp [test,«rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (w i s : Prop) :
    test «rav-huna» w i s ∧ ¬test «rav-huna» w False s ∧ ¬test «rav-nahman-b-yitzhak» w i s ↔ w ∧ i ∧ ¬s := by
  simp [test,«rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.KavulExplanations
