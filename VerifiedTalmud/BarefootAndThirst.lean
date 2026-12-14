import VerifiedTalmud.Catalog
/-! 77a:13. The pair records going barefoot and thirst. The reading ties the first to sin. The second consequence is tied to idle speech. Each warning is read as its own condition. -/
namespace Talmud.BarefootAndThirst
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "מהכא", "(ירמיהו", "ב,", "כה)", "מנעי", "רגלך", "מיחף", "וגרונך", "מצמאה", "מנעי", "עצמך", "מן", "החטא", "כדי", "שלא", "יבא", "רגלך", "לידי", "יחוף", "מנעי", "לשונך", "מדברים", "בטלים", "כדי", "שלא", "יבא", "גרונך", "לידי", "צמאה"]

abbrev outcome (sin idleTalk : Bool) : Bool × Bool := (sin, idleTalk)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 15).take 10 = ["מנעי", "עצמך", "מן", "החטא", "כדי", "שלא", "יבא", "רגלך", "לידי", "יחוף"]) ∧
    ((outcome s i).1 = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 25).take 10 = ["מנעי", "לשונך", "מדברים", "בטלים", "כדי", "שלא", "יבא", "גרונך", "לידי", "צמאה"]) ∧
    (outcome s i = (false, false) ↔ s = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.BarefootAndThirst
