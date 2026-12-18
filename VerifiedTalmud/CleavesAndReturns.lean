import VerifiedTalmud.Catalog
/-! 33a:1. The flag says whether he cleaves to it. He goes back to idolatry. -/
namespace Talmud.CleavesAndReturns
open Catalog

def words : List String := ["דאביק", "בה", "מהדר", "הדר", "אזיל"]

abbrev returns2883 (cleaves : Bool) : Bool := cleaves

theorem textualCase  :
    ((words.drop 0).take 2 = ["דאביק", "בה"]) ∧
    (returns2883 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מהדר", "הדר", "אזיל"]) ∧
    (returns2883 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CleavesAndReturns
