import VerifiedTalmud.Catalog
/-! 39a:24–25. A preference can be acted on in this model only without delaying the mitzvah. Both rankings leave the request denied. Even granting priority to the eldest, his absence prevents acting on it now. Refusal to wait therefore cannot resolve priority. -/
namespace Talmud.WaitingForTheAbsentBrother
open Catalog

def paragraph24 : List String := ["תנן", "תלה", "בקטן", "עד", "שיגדיל", "אין", "שומעין", "לו", "ואי", "ביאת", "קטן", "עדיפא", "אמאי", "אין", "שומעין", "לו", "נינטר", "דלמא", "גדיל", "ומייבם"]
def paragraph25 : List String := ["וליטעמיך", "ובגדול", "עד", "שיבא", "ממדינת", "הים", "אין", "שומעין", "לו", "אמאי", "נינטר", "דלמא", "אתי", "וחליץ", "אלא", "כל", "שהויי", "מצוה", "לא", "משהינן"]

def words : List String := paragraph24 ++ paragraph25
abbrev actOnPreference (delayNeeded preferred : Bool) := preferred && !delayNeeded

theorem textualCase (p : Bool) :
    ((words.drop 1).take 7 = ["תלה", "בקטן", "עד", "שיגדיל", "אין", "שומעין", "לו"]) ∧
    (actOnPreference true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 21).take 8 = ["ובגדול", "עד", "שיבא", "ממדינת", "הים", "אין", "שומעין", "לו"] ∧
     (words.drop 35).take 5 = ["כל", "שהויי", "מצוה", "לא", "משהינן"]) ∧
    (actOnPreference true true = actOnPreference true false ∧ actOnPreference false true ≠ actOnPreference false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingForTheAbsentBrother
