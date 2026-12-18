import VerifiedTalmud.Catalog
/-! 63a:12. The flag says whether one follows his reading. Wage accrues throughout. -/
namespace Talmud.WhatForcedReishLakish
open Catalog

def words : List String := ["ומאי", "דוחקיה", "דריש", "לקיש", "לאוקמיה", "למתניתין", "בישנה", "לשכירות", "מתחילה", "ועד", "סוף", "ובדיהב", "לה"]

abbrev continuous3093 (reishLakish : Bool) : Bool := reishLakish

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומאי", "דוחקיה", "דריש", "לקיש"]) ∧
    (continuous3093 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["לאוקמיה", "למתניתין", "בישנה", "לשכירות", "מתחילה", "ועד", "סוף"]) ∧
    (continuous3093 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatForcedReishLakish
