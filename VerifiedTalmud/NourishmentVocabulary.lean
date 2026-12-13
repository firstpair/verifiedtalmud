import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 35b:16-18. Rav Huna distinguishes a vow concerning everything that nourishes from the five-grain scope invoked for a blessing. Oil is then treated as nourishing.
MODEL: Compare only the vocabulary tests assuming the five grains nourish. The grain condition is necessary for this blessing, not a complete blessing rule.
-/
namespace Talmud.NourishmentVocabulary
open Catalog

def test (v : Person) (grain nourishes vow : Prop) := v=«rav-huna» ∧ (grain → nourishes) ∧ ((vow ∧ nourishes) ∨ (¬vow ∧ grain))

theorem criterion (g n : Prop) :
    test «rav-huna» g n True ∧ ¬test «rav-huna» g n False ↔ n ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (g n : Prop) :
    test «rav-huna» g n False ↔ test «rav-huna» g n True ∧ g := by
  simp [test] at * <;> grind

end Talmud.NourishmentVocabulary
