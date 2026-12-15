import VerifiedTalmud.Catalog
/-! 78b:15–16. Encode only the stated implication. A fall without pride remains logically possible. Counter the denial with a finite witness for any current time. No specific date is asserted. -/
namespace Talmud.TheHeightsAndTheDeferredReckoning
open Catalog

def paragraph15 : List String := ["ולהבה", "מקרית", "סיחון", "מקרית", "צדיקים", "שנקראו", "שיחין", "אכלה", "ער", "מואב", "זה", "המהלך", "אחר", "יצרו", "כעיר", "זה", "שמהלך", "אחר", "סיחה", "נאה", "בעלי", "במות", "ארנון", "אלו", "גסי", "הרוח", "דאמר", "מר", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "נופל", "בגיהנם"]
def paragraph16 : List String := ["ונירם", "אמר", "רשע", "אין", "רם", "אבד", "חשבון", "אבד", "חשבונו", "של", "עולם", "עד", "דיבון", "אמר", "הקב\"ה", "המתן", "עד", "שיבא", "דין", "ונשים"]

def words : List String := paragraph15 ++ paragraph16
abbrev compatible (proud falls : Bool) := proud = true → falls = true
abbrev pending (now judgment : Nat) := now < judgment

theorem textualCase  :
    ((words.drop 20).take 6 = ["בעלי", "במות", "ארנון", "אלו", "גסי", "הרוח"] ∧
     (words.drop 28).take 8 = ["כל", "אדם", "שיש", "בו", "גסות", "הרוח", "נופל", "בגיהנם"]) ∧
    (¬ compatible true false ∧ compatible false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (now delay : Nat) :
    ((words.drop 41).take 6 = ["אבד", "חשבון", "אבד", "חשבונו", "של", "עולם"] ∧
     (words.drop 51).take 4 = ["המתן", "עד", "שיבא", "דין"]) ∧
    (pending now (now + delay + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold pending
  omega

end Talmud.TheHeightsAndTheDeferredReckoning
