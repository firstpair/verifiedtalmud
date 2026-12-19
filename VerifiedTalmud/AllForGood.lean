import VerifiedTalmud.Catalog
/-! 61a:1. Yes. Good. -/
namespace Talmud.AllForGood
open Catalog

def words : List String := ["הכל", "לטובה:"]

abbrev good4649 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["הכל"]) ∧
    (good4649 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["לטובה:"]) ∧
    (good4649 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllForGood
