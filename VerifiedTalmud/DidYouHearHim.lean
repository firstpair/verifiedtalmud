import VerifiedTalmud.Catalog
/-! 18b:1. Asked. Yes. -/
namespace Talmud.DidYouHearHim
open Catalog

def words : List String := ["מי", "שמעת", "ליה"]

abbrev asked4381 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מי", "שמעת"]) ∧
    (asked4381 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["ליה"]) ∧
    (asked4381 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DidYouHearHim
