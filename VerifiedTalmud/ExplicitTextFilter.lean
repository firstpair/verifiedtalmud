import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 4a:12-14. Shmuel excludes liability for rulings against a point admitted by the Sadducees. Two suggested readings encounter textual objections.
MODEL: Test survival of this necessary filter alone for the two alternatives.
-/
namespace Talmud.ExplicitTextFilter
open Catalog

def test (v : Person) (a b : Prop) := v=«shmuel-(amora)» ∧ (¬a ∨ ¬b)

def attribution12 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "ב\"ד", "חייבין", "עד", "שיורו", "בדבר", "שאין", "הצדוקין", "מודין", "בו", "אבל", "בדבר", "שהצדוקין", "מודין", "בו", "פטורין", "מאי", "טעמא", "זיל", "קרי", "בי", "רב", "הוא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem criterion (a b : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬test «shmuel-(amora)» a b ↔ a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «shmuel-(amora)» a b ∧ ¬test «shmuel-(amora)» True b ↔ ¬a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ExplicitTextFilter
