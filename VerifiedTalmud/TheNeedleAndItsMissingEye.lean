import VerifiedTalmud.Catalog
/-! 123a:12–13. For the thorn example assume the functional distinction is the presence of the point. The objection concerns the loss of a previously existing part. Keep the ritual classification separate from the proposed Shabbat use. -/
namespace Talmud.TheNeedleAndItsMissingEye
open Catalog

def paragraph12 : List String := ["א\"ל", "תניתוה", "מחט", "של", "יד", "ליטול", "בה", "את", "הקוץ", "וכי", "מה", "איכפת", "ליה", "לקוץ", "בין", "נקובה", "לבין", "שאינה", "נקובה"]
def paragraph13 : List String := ["איתיביה", "מחט", "שניטל", "חררה", "או", "עוקצה", "טהורה"]

def words : List String := paragraph12 ++ paragraph13
abbrev useful (point _eye : Bool) := point
abbrev intactNeedle (point eye : Bool) := point && eye

theorem textualCase (p : Bool) :
    ((words.drop 2).take 7 = ["מחט", "של", "יד", "ליטול", "בה", "את", "הקוץ"] ∧
     (words.drop 14).take 5 = ["בין", "נקובה", "לבין", "שאינה", "נקובה"]) ∧
    (useful p true = useful p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p e : Bool) :
    ((words.drop 20).take 6 = ["מחט", "שניטל", "חררה", "או", "עוקצה", "טהורה"]) ∧
    (useful p e ≠ intactNeedle p e ↔ p = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.TheNeedleAndItsMissingEye
