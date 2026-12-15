import VerifiedTalmud.Catalog
/-! 82b:7–9. For marriage to a woman, the proposed gloss recognizes the completed case only. In the reply the active role is permitted from the outset and the passive role fails even after the fact. -/
namespace Talmud.TwoReadingsOfTheMarriageFormula
open Catalog

def paragraph7 : List String := ["תנן", "אנדרוגינוס", "נושא", "תני", "אם", "נשא"]
def paragraph8 : List String := ["והא", "נושא", "קתני", "וליטעמיך", "מאי", "אבל", "לא", "נישא", "אלא", "מאי", "נישא", "דיעבד", "נושא", "נמי", "דיעבד"]
def paragraph9 : List String := ["אמרי", "לא", "נושא", "לכתחלה", "משמע", "אבל", "לא", "נישא", "דיעבד", "נמי", "לא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev allowed (reply active already : Bool) := active && (reply || already)

theorem textualCase (done : Bool) :
    ((words.drop 3).take 3 = ["תני", "אם", "נשא"] ∧
     (words.drop 18).take 3 = ["נושא", "נמי", "דיעבד"]) ∧
    (allowed false true done = done) := by
  refine ⟨by decide, ?_⟩
  cases done <;> decide

theorem consequence (a d : Bool) :
    ((words.drop 23).take 9 = ["נושא", "לכתחלה", "משמע", "אבל", "לא", "נישא", "דיעבד", "נמי", "לא"]) ∧
    (allowed true a d = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.TwoReadingsOfTheMarriageFormula
