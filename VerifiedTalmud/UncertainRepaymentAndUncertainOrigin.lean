import VerifiedTalmud.Catalog
/-! 118a:5. The second input records established return. With an admitted obligation and no established return the stated ruling requires payment for each of the three origins. Keep return unproved. If the initial obligation itself is uncertain the second ruling exempts the speaker in this case. -/
namespace Talmud.UncertainRepaymentAndUncertainOrigin
open Catalog

def words : List String := ["מתני׳", "האומר", "לחבירו", "גזלתיך", "הלויתני", "הפקדת", "אצלי", "ואיני", "יודע", "אם", "החזרתי", "לך", "אם", "לא", "החזרתי", "לך", "חייב", "לשלם", "אבל", "אם", "אמר", "לו", "איני", "יודע", "אם", "גזלתיך", "אם", "הלויתני", "אם", "הפקדת", "אצלי", "פטור", "מלשלם:"]

abbrev owes121 (established returned : Bool) := established && !returned

theorem textualCase  :
    ((words.drop 3).take 4 = ["גזלתיך", "הלויתני", "הפקדת", "אצלי"] ∧
     (words.drop 7).take 11 = ["ואיני", "יודע", "אם", "החזרתי", "לך", "אם", "לא", "החזרתי", "לך", "חייב", "לשלם"]) ∧
    (owes121 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 22).take 11 = ["איני", "יודע", "אם", "גזלתיך", "אם", "הלויתני", "אם", "הפקדת", "אצלי", "פטור", "מלשלם:"]) ∧
    (owes121 e false = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.UncertainRepaymentAndUncertainOrigin
