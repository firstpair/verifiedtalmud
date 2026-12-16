import VerifiedTalmud.Catalog
/-! 63a:17. After the question, the answer denies both prophetic status and prophetic descent before introducing the tradition. The warning concerns a disciple issuing a ruling in the teacher’s presence. The model tests only the scope of this tradition and makes no prediction about lifespan. -/
namespace Talmud.TraditionInTheTeachersPresence
open Catalog

def words : List String := ["אמרה", "לו", "נביא", "אתה", "אמר", "לה", "לא", "נביא", "אנכי", "ולא", "בן", "נביא", "אנכי", "אלא", "כך", "מקובלני", "כל", "המורה", "הלכה", "בפני", "רבו", "חייב", "מיתה"]

abbrev condition167 (rules present : Bool) := rules && present

theorem textualCase  :
    ((words.drop 6).take 10 = ["לא", "נביא", "אנכי", "ולא", "בן", "נביא", "אנכי", "אלא", "כך", "מקובלני"]) ∧
    ((words.drop 6).take 7 = ["לא","נביא","אנכי","ולא","בן","נביא","אנכי"] ∧ (words.drop 13).take 3 = ["אלא","כך","מקובלני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r p : Bool) :
    ((words.drop 16).take 7 = ["כל", "המורה", "הלכה", "בפני", "רבו", "חייב", "מיתה"]) ∧
    (condition167 r p = false ↔ r = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.TraditionInTheTeachersPresence
