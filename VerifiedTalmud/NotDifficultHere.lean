import VerifiedTalmud.Catalog
/-! 33a:9. The flag says whether the cases are distinguished. Here one case. -/
namespace Talmud.NotDifficultHere
open Catalog

def words : List String := ["לא", "קשיא", "כאן"]

abbrev difficult2929 (distinguished : Bool) : Bool := !distinguished

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "קשיא"]) ∧
    (difficult2929 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כאן"]) ∧
    (difficult2929 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotDifficultHere
