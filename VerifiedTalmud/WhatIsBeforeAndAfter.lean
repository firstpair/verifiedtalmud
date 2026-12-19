import VerifiedTalmud.Catalog
/-! 25b:1. Taught. To teach us. -/
namespace Talmud.WhatIsBeforeAndAfter
open Catalog

def words : List String := ["ומה", "לפנים", "ומה", "לאחור", "קמ\"ל"]

abbrev taught3608 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומה", "לפנים", "ומה", "לאחור"]) ∧
    (taught3608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["קמ\"ל"]) ∧
    (taught3608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsBeforeAndAfter
