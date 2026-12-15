import VerifiedTalmud.Catalog
/-! 93b:21–22. The nerve’s place is recognizable in a whole thigh, so no Jew will buy it from the gentile thinking it was removed. The first flag marks a whole thigh, the second that the nerve’s place is recognizable. A cut thigh may not be sent. -/
namespace Talmud.ThighWithTheSciaticNerveToAGentile
open Catalog

def paragraph21 : List String := ["מתני'", "שולח", "אדם", "ירך", "לעובד", "כוכבים", "שגיד", "הנשה", "בתוכה", "מפני", "שמקומו", "ניכר:"]
def paragraph22 : List String := ["גמ׳", "שלמה", "אין", "חתוכה", "לא", "במאי", "עסקינן", "אילימא", "במקום", "שאין", "מכריזין"]

def words : List String := paragraph21 ++ paragraph22
abbrev maySend (whole recognizable : Bool) : Bool := whole && recognizable

theorem textualCase  :
    ((words.drop 9).take 2 = ["מפני", "שמקומו"]) ∧
    (maySend true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 13).take 4 = ["שלמה", "אין", "חתוכה", "לא"]) ∧
    (maySend false r = false ∧ maySend true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThighWithTheSciaticNerveToAGentile
