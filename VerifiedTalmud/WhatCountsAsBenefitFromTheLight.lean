import VerifiedTalmud.Catalog
import VerifiedTalmud.DistantCandle
/-! 53b:1. Compare actual benefit with the interpretation given immediately afterward at 53b:2. Keep visibility as a common requirement. With the stated implication the tests coincide whenever the flame is unseen or nearby usability already implies actual use. This is a conditional comparison of readings. -/
namespace Talmud.WhatCountsAsBenefitFromTheLight
open Catalog

def words : List String := ["ואין", "מברכין", "על", "הנר", "עד", "שיאותו:"]

abbrev literal1490 (visible actual : Prop) := visible ∧ actual
abbrev nearby1490 (visible possible : Prop) := Talmud.DistantCandle.visible «rav» visible possible

theorem textualCase (v p a : Prop) :
    ((words.drop 0).take 6 = ["ואין", "מברכין", "על", "הנר", "עד", "שיאותו:"]) ∧
    ((nearby1490 v p ∧ ¬literal1490 v a) ↔ v ∧ p ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold literal1490 nearby1490 Talmud.DistantCandle.visible
  grind

theorem consequence (v p a : Prop) :
    ((words.drop 4).take 2 = ["עד", "שיאותו:"]) ∧
    ((a → p) → ((literal1490 v a ↔ nearby1490 v p) ↔ (v → p → a))) := by
  refine ⟨by decide, ?_⟩
  unfold literal1490 nearby1490 Talmud.DistantCandle.visible
  grind

end Talmud.WhatCountsAsBenefitFromTheLight
