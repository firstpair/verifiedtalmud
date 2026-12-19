import VerifiedTalmud.Catalog
/-! 30a:1. The flag says whether straw. Not. -/
namespace Talmud.StrawNotMuktzeWood
open Catalog

def words : List String := ["בערמת", "התבן", "אבל", "לא", "בעצים", "שבמוקצה:"]

abbrev permitted5348 (straw : Bool) : Bool := straw

theorem textualCase  :
    ((words.drop 0).take 2 = ["בערמת", "התבן"]) ∧
    (permitted5348 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["אבל", "לא", "בעצים", "שבמוקצה:"]) ∧
    (permitted5348 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrawNotMuktzeWood
