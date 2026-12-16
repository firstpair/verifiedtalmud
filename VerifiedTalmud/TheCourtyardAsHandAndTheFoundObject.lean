import VerifiedTalmud.Catalog
/-! 10b:18. Both treat the courtyard as an extension of her hand for divorce. The side parameter distinguishes the two readings for a find. The disagreement over the rationale appears only for a found object. The fragment leaves the speakers unnamed. -/
namespace Talmud.TheCourtyardAsHandAndTheFoundObject
open Catalog

def words : List String := ["לענין", "גט", "כולי", "עלמא", "לא", "פליגי", "דחצר", "משום", "ידה", "איתרבאי", "כי", "פליגי", "לענין", "מציאה", "מ\"ס"]

abbrev hand118 (divorce side : Bool) := divorce || side

theorem textualCase (s : Bool) :
    ((words.drop 0).take 10 = ["לענין", "גט", "כולי", "עלמא", "לא", "פליגי", "דחצר", "משום", "ידה", "איתרבאי"]) ∧
    (hand118 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 10).take 4 = ["כי", "פליגי", "לענין", "מציאה"]) ∧
    (hand118 d true ≠ hand118 d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheCourtyardAsHandAndTheFoundObject
