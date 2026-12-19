import VerifiedTalmud.Catalog
/-! 108a:9. Not reclining. The flag says whether left. -/
namespace Talmud.ReclineLeftNotBack
open Catalog

def words : List String := ["פרקדן", "לא", "שמיה", "הסיבה", "הסיבה", "ימין", "לא", "שמה", "הסיבה", "ולא", "עוד", "אלא", "שמא", "יקדים", "קנה", "לוושט", "ויבא", "לידי", "סכנה"]

abbrev reclining4739 (left : Bool) : Bool := left

theorem textualCase  :
    ((words.drop 0).take 4 = ["פרקדן", "לא", "שמיה", "הסיבה"]) ∧
    (reclining4739 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["הסיבה", "ימין", "לא", "שמה", "הסיבה"]) ∧
    (reclining4739 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReclineLeftNotBack
