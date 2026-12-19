import VerifiedTalmud.Catalog
/-! 19a:1. No such case. It regrows. -/
namespace Talmud.LeafRegrows
open Catalog

def words : List String := ["לא", "משכחת", "ליה", "אי", "בטרפא", "הדר", "פארי:"]

abbrev found3737 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["לא", "משכחת", "ליה"]) ∧
    (found3737 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אי", "בטרפא", "הדר", "פארי:"]) ∧
    (found3737 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeafRegrows
