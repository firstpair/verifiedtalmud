import VerifiedTalmud.Catalog
/-! 24b:3. The flag says whether he removed himself from dealings. No. -/
namespace Talmud.RemovedFromDealingsNotTheField
open Catalog

def words : List String := ["שאני", "התם", "דאמר", "כי", "סליק", "נפשיה", "מדין", "ודברים", "מגופה", "דשדה", "לא", "סליק", "נפשיה"]

abbrev keepsField3426 (removedDealings : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["שאני", "התם", "דאמר", "כי", "סליק", "נפשיה", "מדין", "ודברים"]) ∧
    (keepsField3426 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["מגופה", "דשדה", "לא", "סליק", "נפשיה"]) ∧
    (keepsField3426 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemovedFromDealingsNotTheField
