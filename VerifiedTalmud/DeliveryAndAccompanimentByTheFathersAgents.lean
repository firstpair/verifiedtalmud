import VerifiedTalmud.Catalog
/-! 48b:1–2. The recipients are the husband’s agents. Compare delivery by the father with delivery by his agents. In either arrangement contrast accompaniment with a completed handover. -/
namespace Talmud.DeliveryAndAccompanimentByTheFathersAgents
open Catalog

def paragraph1 : List String := ["לרשות", "הבעל", "לנשואין", "מסר", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל", "הלך", "האב", "עם", "שלוחי", "הבעל", "או", "שהלכו", "שלוחי", "האב", "עם", "שלוחי", "הבעל", "הרי", "היא", "ברשות", "האב", "מסרו", "שלוחי", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל:"]
def paragraph2 : List String := ["גמ׳", "מאי", "לעולם", "לאפוקי", "ממשנה", "ראשונה", "דתנן", "הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו", "ואוכלות", "בתרומה", "קמ\"ל", "לעולם:"]

def words : List String := paragraph1 ++ paragraph2
inductive Escort58 where | father | agents deriving DecidableEq
open Escort58
abbrev transferred58 (_who : Escort58) (accompanies : Bool) := !accompanies

theorem textualCase  :
    ((words.drop 3).take 8 = ["מסר", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל"] ∧
     (words.drop 27).take 9 = ["מסרו", "שלוחי", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל:"]) ∧
    (transferred58 father false = true ∧ transferred58 agents false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Escort58) (a : Bool) :
    ((words.drop 11).take 16 = ["הלך", "האב", "עם", "שלוחי", "הבעל", "או", "שהלכו", "שלוחי", "האב", "עם", "שלוחי", "הבעל", "הרי", "היא", "ברשות", "האב"]) ∧
    (transferred58 w a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.DeliveryAndAccompanimentByTheFathersAgents
