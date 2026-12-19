import VerifiedTalmud.Catalog
/-! 60b:8. Asked. Asked. -/
namespace Talmud.WhatIsUsury
open Catalog

def words : List String := ["מתני׳", "איזהו", "נשך", "ואיזהו", "תרבית"]

abbrev asked4298 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מתני׳", "איזהו", "נשך"]) ∧
    (asked4298 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["ואיזהו", "תרבית"]) ∧
    (asked4298 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsUsury
