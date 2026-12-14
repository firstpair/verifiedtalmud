import VerifiedTalmud.Catalog
/-! 33b:6. The first flag marks certain impurity, the second the entry; the mishna holds the impurity of these garments uncertain, so the entry carries no offering. He goes to greet only if a Torah scholar is there (first flag) while he is visiting (second flag); the old woman tells him there is one, Rav Shmuel. Rav Shmuel of Tavakh is left unnamed, since the passage gives no patronymic. -/
namespace Talmud.TavakhScholarGreeting
open Catalog

def words : List String := ["ואין", "חייבין", "עליהן", "על", "ביאת", "מקדש", "וכו'", "רב", "פפא", "איקלע", "לתואך", "אמר", "אי", "איכא", "צורבא", "מרבנן", "הכא", "איזיל", "אקבל", "אפיה", "אמרה", "ליה", "ההיא", "סבתא", "איכא", "הכא", "צורבא", "מרבנן", "ורב", "שמואל", "שמיה", "ותני", "מתניתא", "יהא", "רעוא", "דתהוי", "כוותיה"]

abbrev liableForEntry (certainlyImpure entered : Bool) := certainlyImpure && entered
abbrev goesToGreet (scholarHere visiting : Bool) := scholarHere && visiting

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["רב", "פפא", "איקלע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["ואין", "חייבין", "עליהן", "על", "ביאת", "מקדש"]) ∧
    (liableForEntry false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 8 = ["אי", "איכא", "צורבא", "מרבנן", "הכא", "איזיל", "אקבל", "אפיה"]) ∧
    (goesToGreet true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TavakhScholarGreeting
