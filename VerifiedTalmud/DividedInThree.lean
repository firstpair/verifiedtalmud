import VerifiedTalmud.Catalog
/-! 124a:6. Divided. Three. -/
namespace Talmud.DividedInThree
open Catalog

def words : List String := ["אמר", "מר", "חולקו", "לשלשה"]

abbrev parts3637 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמר", "מר"]) ∧
    (parts3637 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["חולקו", "לשלשה"]) ∧
    (parts3637 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DividedInThree
