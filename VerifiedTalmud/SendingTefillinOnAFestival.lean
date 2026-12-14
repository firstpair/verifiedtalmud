import VerifiedTalmud.Catalog
/-! 15a:8. The third flag selects the reading that answers Abaye’s objection. Use on a weekday alone. -/
namespace Talmud.SendingTefillinOnAFestival
open Catalog

def words : List String := ["זה", "הכלל", "כל", "שנאותין", "בו", "ביום", "טוב:", "רב", "ששת", "שרא", "להו", "לרבנן", "לשדורי", "תפלין", "ביומא", "טבא", "אמר", "ליה", "אביי", "והא", "אנן", "תנן", "כל", "שנאותין", "בו", "ביום", "טוב", "משלחין", "אותו", "הכי", "קאמר", "כל", "שנאותין", "בו", "בחול", "משלחין", "אותו", "ביום", "טוב"]

abbrev maySend (festivalUse weekdayUse weekdayReading : Bool) := (weekdayReading && weekdayUse) || (!weekdayReading && festivalUse)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 7).take 4 = ["רב", "ששת", "שרא", "להו"]) else
  if p = «abaye» then decide ((words.drop 16).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 9 = ["רב", "ששת", "שרא", "להו", "לרבנן", "לשדורי", "תפלין", "ביומא", "טבא"]) ∧
    (maySend false true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 8 = ["כל", "שנאותין", "בו", "בחול", "משלחין", "אותו", "ביום", "טוב"]) ∧
    (maySend f w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.SendingTefillinOnAFestival
