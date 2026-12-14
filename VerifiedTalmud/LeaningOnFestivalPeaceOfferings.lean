import VerifiedTalmud.Catalog
/-! 19a:17. The first flag marks a ruling held by all and the second that the matter is disputed among tannaim. The first flag marks leaning on the Festival and the second slaughter on the Festival. Beit Hillel put both on the Festival; Beit Shammai put the leaning on the eve. -/
namespace Talmud.LeaningOnFestivalPeaceOfferings
open Catalog

def words : List String := ["רב", "יוסף", "אמר", "תנאי", "שקלת", "מעלמא", "תנאי", "היא", "דתני'", "שלמים", "הבאים", "מחמת", "יו\"ט", "ביום", "טוב", "בית", "שמאי", "אומרים", "סומך", "עליהן", "מערב", "יו\"ט", "ושוחטן", "ביו\"ט", "ובית", "הלל", "אומרים", "סומך", "עליהן", "ביום", "טוב", "ושוחטן", "ביום", "טוב"]

abbrev objectionStands (unanimous disputed : Bool) := unanimous && !disputed
abbrev sameDay (leansOnFestival slaughtersOnFestival : Bool) := leansOnFestival == slaughtersOnFestival

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["רב", "יוסף", "אמר", "תנאי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 3 = ["תנאי", "שקלת", "מעלמא"]) ∧
    (objectionStands u true = false ∧ objectionStands u false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 10 = ["ובית", "הלל", "אומרים", "סומך", "עליהן", "ביום", "טוב", "ושוחטן", "ביום", "טוב"]) ∧
    (sameDay l true = l ∧ sameDay true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LeaningOnFestivalPeaceOfferings
