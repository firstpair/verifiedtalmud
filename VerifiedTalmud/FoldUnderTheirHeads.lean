import VerifiedTalmud.Catalog
/-! 69a:1. Needed. Fold under their heads. -/
namespace Talmud.FoldUnderTheirHeads
open Catalog

def words : List String := ["וסיפא", "איצטריכא", "ליה", "פושטין", "ומקפלין", "ומניחין", "תחת", "ראשיהם"]

abbrev underHead4029 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וסיפא", "איצטריכא", "ליה"]) ∧
    (underHead4029 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["פושטין", "ומקפלין", "ומניחין", "תחת", "ראשיהם"]) ∧
    (underHead4029 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoldUnderTheirHeads
