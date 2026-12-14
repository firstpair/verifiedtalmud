import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:1:26. Rabbi Jacob bar Aha distinguishes written and spoken forms in the discussion of Abba Shaul’s rule.
MODEL: The special spelling can occur in reading without sounding it literally. Contrast identifying the offense by spelling alone with requiring the corresponding literal utterance.
-/
namespace Talmud.PronunciationDistinction
open Catalog

def test (v w : Person) (s l : Prop) := v=«abba-shaul» ∧ w=«rabbi-yaakov-b-acha» ∧ (s ∧ l)

theorem criterion (s l : Prop) :
    s ∧ ¬test «abba-shaul» «rabbi-yaakov-b-acha» s l ↔ s ∧ ¬l := by
  simp [test,«abba-shaul»,«rabbi-yaakov-b-acha»] at * <;> grind

theorem boundary (s l : Prop) :
    (test «abba-shaul» «rabbi-yaakov-b-acha» s l ↔ test «abba-shaul» «rabbi-yaakov-b-acha» s (¬l)) ↔ ¬s := by
  simp [test,«abba-shaul»,«rabbi-yaakov-b-acha»] at * <;> grind

end Talmud.PronunciationDistinction
