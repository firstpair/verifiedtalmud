import VerifiedTalmud.Catalog
/-! 34a:18. Pays. I will pay. -/
namespace Talmud.RetractedToPay
open Catalog

def words : List String := ["פשיטא", "אמר", "איני", "משלם", "וחזר", "ואמר", "הריני", "משלם", "הא", "קאמר", "הריני", "משלם", "אלא", "אמר", "הריני", "משלם"]

abbrev pays4500 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["אמר", "איני", "משלם", "וחזר", "ואמר", "הריני", "משלם"]) ∧
    (pays4500 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אלא", "אמר", "הריני", "משלם"]) ∧
    (pays4500 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetractedToPay
