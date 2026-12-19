import VerifiedTalmud.Catalog
/-! 67a:12. One says. Permitted. -/
namespace Talmud.OneWhoPermits
open Catalog

def words : List String := ["מאן", "דאמר", "מותרין"]

abbrev permitted4978 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאן", "דאמר"]) ∧
    (permitted4978 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["מותרין"]) ∧
    (permitted4978 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWhoPermits
