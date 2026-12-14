import VerifiedTalmud.Catalog
/-! 16b:5. The first flag marks that Rav was commenting on the mishna; the second that the mishna includes all creeping animals, even dead ones. Rav stated an independent teaching, so the mishna’s wording does not bind it. -/
namespace Talmud.RavsRulingAndTheCreepingAnimals
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "והא", "רב", "אמתני'", "קאי", "ומתני'", "כל", "השרצים", "קתני", "אפילו", "במיתתן", "(לאו", "דאיכא", "פורתא", "מהאי", "ופורתא", "מהאי)", "אמר", "ליה", "רב", "יוסף", "ההיא", "דיוקא", "דילך", "הוא", "רב", "שמעתא", "בעלמא", "קאמר"]

abbrev constrained (refersToMishna mishnaSaysAll : Bool) := refersToMishna && mishnaSaysAll

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "אביי", "והא"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["והא", "רב", "אמתני'"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 5 = ["אמר", "ליה", "רב", "יוסף", "ההיא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 6 = ["ומתני'", "כל", "השרצים", "קתני", "אפילו", "במיתתן"]) ∧
    (constrained true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 4 = ["רב", "שמעתא", "בעלמא", "קאמר"]) ∧
    (constrained false m = false ∧ constrained true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavsRulingAndTheCreepingAnimals
