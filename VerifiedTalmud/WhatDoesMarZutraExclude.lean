import VerifiedTalmud.Catalog
/-! 128b:11. The flag says whether there is another view to exclude. The Gemara asks. -/
namespace Talmud.WhatDoesMarZutraExclude
open Catalog

def words : List String := ["ואלא", "הלכתא", "לאפוקי", "מאי"]

abbrev excludes3065 (other : Bool) : Bool := other

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואלא", "הלכתא"]) ∧
    (excludes3065 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לאפוקי", "מאי"]) ∧
    (excludes3065 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatDoesMarZutraExclude
