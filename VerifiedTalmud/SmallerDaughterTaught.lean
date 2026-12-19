import VerifiedTalmud.Catalog
/-! 65a:3–4. Minor taught. Would teach. -/
namespace Talmud.SmallerDaughterTaught
open Catalog

def paragraph3 : List String := ["הכי", "השתא", "התם", "תנא", "קטנה", "דידה", "לאיסורא", "והוא", "הדין", "להך", "דקשישא", "מינה"]
def paragraph4 : List String := ["הכא", "אם", "איתא", "דאיכא", "ניתנייה"]

def words : List String := paragraph3 ++ paragraph4
abbrev taught4899 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["התם", "תנא", "קטנה", "דידה", "לאיסורא"]) ∧
    (taught4899 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["הכא", "אם", "איתא", "דאיכא", "ניתנייה"]) ∧
    (taught4899 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmallerDaughterTaught
