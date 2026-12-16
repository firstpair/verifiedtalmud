import VerifiedTalmud.Catalog
/-! 105a:22. Use the aligned expansion of the mishna. Each of the three listed conditions suffices for invalidity in this list. No claim of sufficiency for validity outside the list follows. The distinction on 105b explains the abbreviated citation. Both positions deny release to marry outside. They differ over whether the act bars subsequent levirate marriage. -/
namespace Talmud.WhatInvalidHalitzaLeavesOpen
open Catalog

def words : List String := ["חרש", "שנחלץ", "וכו':"]

abbrev invalid952 (deafMan deafWoman minorMan : Bool) := deafMan || deafWoman || minorMan
abbrev effect952 (release barsLevirate : Bool) := (release, barsLevirate)

theorem textualCase (m w k : Bool) :
    ((words.drop 0).take 3 = ["חרש", "שנחלץ", "וכו':"]) ∧
    (invalid952 m w k = false ↔ m = false ∧ w = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> cases k <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["חרש", "שנחלץ", "וכו':"]) ∧
    ((effect952 false true).1 = (effect952 false false).1 ∧ (effect952 false true).2 ≠ (effect952 false false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatInvalidHalitzaLeavesOpen
