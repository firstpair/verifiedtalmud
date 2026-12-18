import VerifiedTalmud.Catalog
/-! 84a:1. The flag says whether it is on time. Lest it be derived a fortiori. -/
namespace Talmud.LateCircumcision
open Catalog

def words : List String := ["ולא", "מילה", "שלא", "בזמנה", "הבאה", "מק\"ו"]

abbrev overrides2901 (onTime : Bool) : Bool := onTime

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "מילה", "שלא", "בזמנה"]) ∧
    (overrides2901 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["הבאה", "מק\"ו"]) ∧
    (overrides2901 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LateCircumcision
