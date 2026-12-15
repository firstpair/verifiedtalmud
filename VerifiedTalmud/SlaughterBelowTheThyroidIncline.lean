import VerifiedTalmud.Catalog
/-! 19a:1. The halakha: from the incline of the thyroid cartilage and below the slaughter is valid; the numbers are depths along the windpipe, cut first, incline second. It fits the view that one who left part of the arytenoid ring has slaughtered validly, since the ring reaches beyond this point. -/
namespace Talmud.SlaughterBelowTheThyroidIncline
open Catalog

def words : List String := ["והלכתא", "משיפוי", "כובע", "ולמטה", "כשרה", "והיינו", "דשייר", "בחיטי"]

abbrev validCut (cutPos inclinePos : Nat) : Bool := decide (cutPos ≥ inclinePos)

theorem textualCase  :
    ((words.drop 0).take 5 = ["והלכתא", "משיפוי", "כובע", "ולמטה", "כשרה"]) ∧
    (validCut 5 3 = true ∧ validCut 2 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["והיינו", "דשייר", "בחיטי"]) ∧
    (validCut 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterBelowTheThyroidIncline
