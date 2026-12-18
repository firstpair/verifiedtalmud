import VerifiedTalmud.Catalog
/-! 28a:10. The mishna distinguishes only by ownership during Passover. The verse “no leaven shall be seen with you” is cited as the reason. The second flag records whether Passover elapsed while it was owned. The rule in this mishna is a penalty for leaven kept through the festival. -/
namespace Talmud.LeavenAfterPassover
open Catalog

def words : List String := ["מתני׳", "חמץ", "של", "נכרי", "שעבר", "עליו", "הפסח", "מותר", "בהנאה", "ושל", "ישראל", "אסור", "בהנאה", "שנאמר", "(שמות", "יג,", "ז)", "לא", "יראה", "לך", "שאור:"]

abbrev forbidden2154 (jewishOwner elapsed : Bool) := jewishOwner && elapsed

theorem textualCase (j : Bool) :
    ((words.drop 1).take 8 = ["חמץ", "של", "נכרי", "שעבר", "עליו", "הפסח", "מותר", "בהנאה"] ∧
     (words.drop 9).take 4 = ["ושל", "ישראל", "אסור", "בהנאה"]) ∧
    (forbidden2154 j true = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    ((words.drop 4).take 3 = ["שעבר", "עליו", "הפסח"]) ∧
    (forbidden2154 j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.LeavenAfterPassover
