import VerifiedTalmud.Catalog
/-! 63b:8. The flags record sleeping in the enclosure and a married couple lodging there. The verse is applied only under the stated condition. -/
namespace Talmud.SleepingInCoupleRoom
open Catalog

def words : List String := ["אמר", "רב", "ברונא", "אמר", "רב", "כל", "הישן", "בקילעא", "שאיש", "ואשתו", "שרויין", "בה", "עליו", "הכתוב", "אומר", "(מיכה", "ב,", "ט)", "נשי", "עמי", "תגרשון", "מבית", "תענוגיה"]

abbrev censured (sleeps coupleLodges : Bool) := sleeps && coupleLodges

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 2).take 1 = ["ברונא"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["ברונא", "אמר", "רב"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 7 = ["כל", "הישן", "בקילעא", "שאיש", "ואשתו", "שרויין", "בה"]) ∧
    (censured s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["נשי", "עמי", "תגרשון", "מבית", "תענוגיה"]) ∧
    (censured s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SleepingInCoupleRoom
