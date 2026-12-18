import VerifiedTalmud.Catalog
/-! 174b:1. The flag says whether both exempt the orphans. The Gemara asks. -/
namespace Talmud.WhatIsBetweenThem
open Catalog

def words : List String := ["מאי", "בינייהו"]

abbrev differ3069 (bothExempt : Bool) : Bool := bothExempt

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאי"]) ∧
    (differ3069 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בינייהו"]) ∧
    (differ3069 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsBetweenThem
