import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 38b:5-7. Abaye challenges Rav Yosef’s proposal to permit placing a pot alongside the oven.
MODEL: For the oven compare alongside versus atop or inside. The proposal allows only alongside, the supporting baraita excludes all three. For the baraita alone add the adjacent kupah which is permitted only with lighter fuel.
-/
namespace Talmud.OvenAdjacencyChallenge
open Catalog

def test (v : Person) (o k l : Prop) := v=«rav-yosef-b-chiyya» ∧ o ∧ l ∨ v=«abaye» ∧ ¬o ∧ k ∧ l

theorem criterion (k l : Prop) :
    test «rav-yosef-b-chiyya» True k l ∧ ¬test «abaye» True k l ↔ l := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (o k : Prop) :
    test «abaye» o k True ∧ ¬test «abaye» o False True ↔ ¬o ∧ k := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.OvenAdjacencyChallenge
