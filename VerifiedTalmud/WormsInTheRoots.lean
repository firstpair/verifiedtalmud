import VerifiedTalmud.Catalog
/-! 67b:5. The flag says whether the worms are in the roots. Worms in the roots of olive trees and vines. -/
namespace Talmud.WormsInTheRoots
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "תולעת", "שבעיקרי", "זיתים", "ושבעיקרי", "גפנים", "ש\"מ"]

abbrev inTree2894 (roots : Bool) : Bool := roots

theorem textualCase  :
    ((words.drop 0).take 2 = ["דיקא", "נמי"]) ∧
    (inTree2894 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["דקתני", "תולעת", "שבעיקרי", "זיתים", "ושבעיקרי", "גפנים", "ש\"מ"]) ∧
    (inTree2894 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WormsInTheRoots
