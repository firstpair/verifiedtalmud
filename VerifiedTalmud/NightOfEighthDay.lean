import VerifiedTalmud.Catalog
/-! 8a:5. Fix three sightings on the night entering day eight. On the suggested reading, the first baraita treats the required time as reached. It treats the night as premature. This formalizes the proposed explanation without resolving the ensuing discussion. -/
namespace Talmud.NightOfEighthDay
open Catalog

def words : List String := ["נימא", "כתנאי", "זב", "שראה", "ג'", "ראיות", "בליל", "ח'", "תני", "חדא", "מביא", "ותניא", "אידך", "אינו", "מביא", "מאי", "לאו", "תנאי", "היא", "דהא", "דתניא", "מביא", "קסבר", "לילה", "אין", "מחוסר", "זמן", "והדתני", "אין", "מביא", "קסבר", "לילה", "מחוסר", "זמן"]

inductive NightStatus where
  | timeReached
  | tooEarly
def additionalOffering : NightStatus → Bool
  | .timeReached => true
  | .tooEarly => false

theorem textualCase  :
    ((words.drop 2).take 6 = ["זב", "שראה", "ג'", "ראיות", "בליל", "ח'"] ∧
     (words.drop 21).take 6 = ["מביא", "קסבר", "לילה", "אין", "מחוסר", "זמן"]) ∧
    (additionalOffering .timeReached = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : NightStatus) :
    ((words.drop 28).take 6 = ["אין", "מביא", "קסבר", "לילה", "מחוסר", "זמן"]) ∧
    (additionalOffering x = false ↔ x = .tooEarly) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [additionalOffering]

end Talmud.NightOfEighthDay
