import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 41b:28-29. Rav Pappa retains the produce’s place while the objection quotes Rabbi Nehemiah and Rabbi Eliezer ben Yaakov.
MODEL: Compare recovery upon return, assuming removal beyond the boundary. Track the human returner’s intentionality, without inferring a rule for eating.
-/
namespace Talmud.FruitReturnAgency
open Catalog

def test (v : Person) (r i : Prop) := r ∧ (v=«rav-pappa» ∨ v=«rabbi-nehemiyah» ∧ ¬i)

theorem criterion (r i : Prop) :
    test «rav-pappa» r i ∧ ¬test «rabbi-nehemiyah» r i ↔ r ∧ i := by
  simp [test,«rav-pappa»,«rabbi-nehemiyah»] at * <;> grind

theorem boundary (r i : Prop) :
    test «rav-pappa» r i ↔ (test «rabbi-nehemiyah» r i ∨ test «rabbi-nehemiyah» r (¬i)) := by
  simp [test,«rav-pappa»,«rabbi-nehemiyah»] at * <;> grind

end Talmud.FruitReturnAgency
