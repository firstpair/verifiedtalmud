import VerifiedTalmud.Catalog
import VerifiedTalmud.YosefAndAnAmbiguousObservation
/-! 71a:17. The parallel preserves the same opening twenty-four words, including the attribution to Yosef. The next word is already different. Apply the parallel’s model of two possible causes. Even knowing whether food was offered and whether the dog followed cannot always recover the other cause. The food explanation is present in this text as well. -/
namespace Talmud.YosefAndTheSharedOpeningAboutTheDog
open Catalog

def words : List String := ["אלא", "הא", "דתני", "רב", "יוסף", "ארמלתא", "לא", "תרבי", "כלבא", "ולא", "תשרי", "בר", "בי", "רב", "באושפיזא", "בשלמא", "בר", "בי", "רב", "צניע", "לה", "אלא", "כלבא", "כיון", "דמסריך", "בה", "מירתתא", "אמרי", "כיון", "דכי", "שדיא", "ליה", "אומצא", "מסריך", "בתרה", "אמרי", "אינשי", "משום", "אומצא", "דשדיא", "ליה", "הוא", "דמסריך"]

def other := YosefAndAnAmbiguousObservation.paragraph8

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אלא", "הא", "דתני", "רב", "יוסף"] ∧
     (words.drop 15).take 6 = ["בשלמא", "בר", "בי", "רב", "צניע", "לה"] ∧
     (words.drop 21).take 3 = ["אלא", "כלבא", "כיון"]) ∧
    (words.take 24 = other.take 24 ∧ words[24]? ≠ other[24]? ∧ words[25]? = other[25]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 4 = ["דכי", "שדיא", "ליה", "אומצא"] ∧
     (words.drop 35).take 4 = ["אמרי", "אינשי", "משום", "אומצא"] ∧
     (words.drop 41).take 2 = ["הוא", "דמסריך"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ x y, f y (YosefAndAnAmbiguousObservation.follows x y) = x) := by
  refine ⟨by decide, ?_⟩
  exact YosefAndAnAmbiguousObservation.consequence.2

end Talmud.YosefAndTheSharedOpeningAboutTheDog
