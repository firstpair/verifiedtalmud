import VerifiedTalmud.Catalog
/-! 55a:11–12. The first flag marks that the gentile handled the grapes, the second that the juice has flowed down into the vat. The wine becomes libation wine only once it reaches the vat. With the flags as above: in the press the juice has not reached the vat, so his touch does not make it libation wine. -/
namespace Talmud.WinepressTroddenByAGentile
open Catalog

def paragraph11 : List String := ["מתני׳", "לוקחין", "גת", "בעוטה", "מן", "העובד", "כוכבים", "אף", "על", "פי", "שהוא", "נוטל", "בידו", "ונותן", "לתפוח", "ואינו", "עושה", "יין", "נסך", "עד", "שירד", "לבור", "ירד", "לבור", "מה", "שבבור", "אסור", "והשאר", "מותר"]
def paragraph12 : List String := ["דורכין", "עם", "העובד", "כוכבים", "בגת"]

def words : List String := paragraph11 ++ paragraph12
abbrev nesekh (gentileTouched reachedVat : Bool) := gentileTouched && reachedVat

theorem textualCase (t : Bool) :
    ((words.drop 15).take 7 = ["ואינו", "עושה", "יין", "נסך", "עד", "שירד", "לבור"]) ∧
    (nesekh t false = false ∧ nesekh true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 29).take 5 = ["דורכין", "עם", "העובד", "כוכבים", "בגת"]) ∧
    (nesekh true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WinepressTroddenByAGentile
