import VerifiedTalmud.Catalog
/-! 73b:1. Alley. Both. -/
namespace Talmud.PartneredInAlley
open Catalog

def words : List String := ["ואם", "נשתתפו", "במבוי", "מותרין", "כאן", "וכאן"]

abbrev permitted5669 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואם", "נשתתפו", "במבוי"]) ∧
    (permitted5669 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["מותרין", "כאן", "וכאן"]) ∧
    (permitted5669 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartneredInAlley
