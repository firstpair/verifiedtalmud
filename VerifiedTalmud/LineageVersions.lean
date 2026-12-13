import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 76b:2-3. The alternate report pairs Rabbi Meir’s investigation rule with Rav Ḥama bar Gurya’s objection-triggered investigation.
MODEL: Assume the stricter demand applies in the cases under discussion. Compare both with a candidate unrestricted presumption of fitness.
-/
namespace Talmud.LineageVersions
open Catalog

def test (v : Person) (o p : Prop) := v=«rabbi-meir» ∨ v=«rav-hama-b-gurya» ∧ o ∧ ¬p

theorem criterion (o p : Prop) :
    test «rabbi-meir» o p ∧ ¬test «rav-hama-b-gurya» o p ↔ ¬o ∨ p := by
  simp [test,«rabbi-meir»,«rav-hama-b-gurya»] at * <;> grind

theorem boundary (o : Prop) :
    (test «rabbi-meir» o False ↔ test «rav-hama-b-gurya» o False) ∧ ¬test «rav-hama-b-gurya» o True ↔ o := by
  simp [test,«rabbi-meir»,«rav-hama-b-gurya»] at * <;> grind

end Talmud.LineageVersions
