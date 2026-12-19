import VerifiedTalmud.Catalog
/-! 44b:1. Not liened. The flag says whether still present. -/
namespace Talmud.MovablesNotLiened
open Catalog

def words : List String := ["בסתמא", "דלא", "משתעבדא", "ליה", "מאי", "טעמא", "מטלטלי", "נינהו", "ומטלטלי", "לבע\"ח", "לא", "משתעבדי", "ואע\"ג", "דכתב", "ליה", "מגלימא", "דעל", "כתפיה", "הני", "מילי", "דאיתנהו", "בעינייהו", "אבל", "ליתנהו", "בעינייהו", "לא"]

abbrev liened4421 (present : Bool) : Bool := present

theorem textualCase  :
    ((words.drop 8).take 4 = ["ומטלטלי", "לבע\"ח", "לא", "משתעבדי"]) ∧
    (liened4421 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["הני", "מילי", "דאיתנהו", "בעינייהו"]) ∧
    (liened4421 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovablesNotLiened
