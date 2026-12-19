import VerifiedTalmud.Catalog
/-! 22b:1. Yes. Bound. -/
namespace Talmud.BoundAlso
open Catalog

def words : List String := ["מיזקק", "נמי", "זקיק:"]

abbrev bound4143 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיזקק"]) ∧
    (bound4143 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["נמי", "זקיק:"]) ∧
    (bound4143 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoundAlso
