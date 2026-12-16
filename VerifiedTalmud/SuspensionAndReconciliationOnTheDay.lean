import VerifiedTalmud.Catalog
/-! 85b:7. Holding the other conditions fixed, the mishna distinguishes immediate atonement for lighter offenses from suspension for graver ones. For an interpersonal offense, the modeled conditions include repentance, no calculated reliance on the day and appeasement of the injured person. -/
namespace Talmud.SuspensionAndReconciliationOnTheDay
open Catalog

def words : List String := ["מתני׳", "חטאת", "ואשם", "ודאי", "מכפרין", "מיתה", "ויוה\"כ", "מכפרין", "עם", "התשובה", "תשובה", "מכפרת", "על", "עבירות", "קלות", "על", "עשה", "ועל", "לא", "תעשה", "ועל", "החמורות", "הוא", "תולה", "עד", "שיבא", "יוה\"כ", "ויכפר", "האומר", "אחטא", "ואשוב", "אחטא", "ואשוב", "אין", "מספיקין", "בידו", "לעשות", "תשובה", "אחטא", "ויוה\"כ", "מכפר", "אין", "יוה\"כ", "מכפר", "עבירות", "שבין", "אדם", "למקום", "יוה\"כ", "מכפר", "עבירות", "שבין", "אדם", "לחבירו", "אין", "יוה\"כ", "מכפר", "עד", "שירצה", "את", "חבירו"]

abbrev pending494 (severe day : Bool) := severe && !day
abbrev day494 (repents exploits personal appeased : Bool) := repents && !exploits && (!personal || appeased)

theorem textualCase (s d : Bool) :
    ((words.drop 10).take 5 = ["תשובה", "מכפרת", "על", "עבירות", "קלות"] ∧
     (words.drop 20).take 8 = ["ועל", "החמורות", "הוא", "תולה", "עד", "שיבא", "יוה\"כ", "ויכפר"]) ∧
    (pending494 s d = true ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (r x a : Bool) :
    ((words.drop 38).take 6 = ["אחטא", "ויוה\"כ", "מכפר", "אין", "יוה\"כ", "מכפר"] ∧
     (words.drop 50).take 11 = ["עבירות", "שבין", "אדם", "לחבירו", "אין", "יוה\"כ", "מכפר", "עד", "שירצה", "את", "חבירו"]) ∧
    (day494 r x true a = true ↔ r = true ∧ x = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases x <;> cases a <;> decide

end Talmud.SuspensionAndReconciliationOnTheDay
