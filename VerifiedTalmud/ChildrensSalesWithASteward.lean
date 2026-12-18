import VerifiedTalmud.Catalog
/-! 70a:3–4. The flag says whether there is a steward. No. -/
namespace Talmud.ChildrensSalesWithASteward
open Catalog

def paragraph3 : List String := ["תנן", "התם", "הפעוטות", "מקחן", "מקח", "וממכרן", "מכר", "במטלטלים"]
def paragraph4 : List String := ["אמר", "רפרם", "לא", "שנו", "אלא", "שאין", "שם", "אפוטרופוס", "אבל", "יש", "שם", "אפוטרופוס", "אין", "מקחן", "מקח", "ואין", "ממכרן", "מכר"]

def words : List String := paragraph3 ++ paragraph4
abbrev valid3179 (steward : Bool) : Bool := !steward

theorem textualCase  :
    ((words.drop 2).take 6 = ["הפעוטות", "מקחן", "מקח", "וממכרן", "מכר", "במטלטלים"]) ∧
    (valid3179 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 10 = ["אבל", "יש", "שם", "אפוטרופוס", "אין", "מקחן", "מקח", "ואין", "ממכרן", "מכר"]) ∧
    (valid3179 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrensSalesWithASteward
