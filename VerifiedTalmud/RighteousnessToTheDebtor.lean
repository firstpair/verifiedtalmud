import VerifiedTalmud.Catalog
/-! 114a:1. The flag says whether righteousness is required. “It shall be righteousness to you.” -/
namespace Talmud.RighteousnessToTheDebtor
open Catalog

def words : List String := ["איברא", "עליה", "קרמי", "משום", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה"]

abbrev obliged3199 (righteousness : Bool) : Bool := righteousness

theorem textualCase  :
    ((words.drop 0).take 3 = ["איברא", "עליה", "קרמי"]) ∧
    (obliged3199 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["ולך", "תהיה", "צדקה"]) ∧
    (obliged3199 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RighteousnessToTheDebtor
