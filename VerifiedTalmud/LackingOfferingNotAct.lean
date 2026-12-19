import VerifiedTalmud.Catalog
/-! 105b:1. Offering. No. -/
namespace Talmud.LackingOfferingNotAct
open Catalog

def words : List String := ["מחוסר", "קריבה", "לאו", "כמחוסר", "מעשה", "דמי"]

abbrev likeAct5449 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["מחוסר", "קריבה"]) ∧
    (likeAct5449 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["לאו", "כמחוסר", "מעשה", "דמי"]) ∧
    (likeAct5449 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LackingOfferingNotAct
