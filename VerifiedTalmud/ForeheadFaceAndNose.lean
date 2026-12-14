import VerifiedTalmud.Catalog
/-! 46b:12. The flags record that they saw the forehead, the features of the face, and the nose. Without the nose they may not testify. Abaye, or Rav Kahana by another version, cites the verse; Rav Kahana is not linked. Both forehead and face together with the nose. -/
namespace Talmud.ForeheadFaceAndNose
open Catalog

def words : List String := ["תא", "שמע", "פדחת", "בלא", "פרצוף", "פנים", "פרצוף", "פנים", "בלא", "פדחת", "אין", "מעידין", "עד", "שיהו", "שניהם", "עם", "החוטם", "ואמר", "אביי", "ואיתימא", "רב", "כהנא", "מאי", "קראה", "(ישעיהו", "ג,", "ט)", "הכרת", "פניהם", "ענתה", "בם", "שאני", "עדות", "אשה", "דאחמירו", "בה", "רבנן"]

abbrev mayTestify (forehead face nose : Bool) := forehead && face && nose

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 3 = ["ואמר", "אביי", "ואיתימא"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["פדחת", "בלא", "פרצוף", "פנים"]) ∧
    (mayTestify f p false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["עד", "שיהו", "שניהם", "עם", "החוטם"]) ∧
    (mayTestify true true true = true ∧ mayTestify true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForeheadFaceAndNose
