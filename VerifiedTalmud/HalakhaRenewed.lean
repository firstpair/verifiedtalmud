import VerifiedTalmud.Catalog
/-! 135b:1. Yes. A halakha. -/
namespace Talmud.HalakhaRenewed
open Catalog

def words : List String := ["ונתחדשה", "הלכה"]

abbrev renewed4066 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ונתחדשה"]) ∧
    (renewed4066 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["הלכה"]) ∧
    (renewed4066 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaRenewed
