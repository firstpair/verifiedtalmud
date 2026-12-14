import VerifiedTalmud.Catalog
/-! 28b:5. The first flag selects Rabbi Yehuda’s opinion. The second marks preparation of the food itself as opposed to its aids. The damaged knife, the bent spit and the raking of the oven are all classed as aids in the exposition. -/
namespace Talmud.FoodPreparationAids
open Catalog

def words : List String := ["דרש", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "אחד", "סכין", "שנפגמה", "ואחד", "שפוד", "שנרצם", "ואחד", "גריפת", "תנור", "וכירים", "ביום", "טוב", "באנו", "למחלוקת", "ר'", "יהודה", "ורבנן", "דתניא", "אין", "בין", "יו\"ט", "לשבת", "אלא", "אוכל", "נפש", "בלבד", "ר'", "יהודה", "מתיר", "אף", "מכשירי", "אוכל", "נפש"]

abbrev allowed (yehuda foodItself : Bool) := foodItself || yehuda

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 3 = ["אוכל", "נפש", "בלבד"]) ∧
    (allowed false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 5 = ["מתיר", "אף", "מכשירי", "אוכל", "נפש"]) ∧
    (allowed true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FoodPreparationAids
