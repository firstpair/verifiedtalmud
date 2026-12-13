import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 34b:5-6. Rabbi Yehuda takes both preliminary exclusions from a single expression and assigns the other expression to the bride.
MODEL: Model coverage of three named cases by the two phrases. The first covers the initial and atypical cases for Rabbi Yehuda and the second covers the bride. Compare the narrower distribution of the Rabbis.
-/
namespace Talmud.BrideExclusionReading
open Catalog

def test (v : Person) (i a b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (((i ∨ a) ∨ b))

theorem criterion (i a b : Prop) :
    (test «rabbi-yehudah-b-ilai» i a b ∧ ¬(i ∨ a)) ↔ b ∧ ¬i ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (i a b : Prop) :
    (¬test «rabbi-yehudah-b-ilai» i a False ↔ ¬i ∧ ¬a) ∧ (¬test «rabbi-yehudah-b-ilai» False False b ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.BrideExclusionReading
