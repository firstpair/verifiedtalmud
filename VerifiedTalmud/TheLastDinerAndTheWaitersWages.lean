import VerifiedTalmud.Catalog
/-! 86b:12. The first amount is the diner’s share of the extension and the second is the charge for individual service. Only additional wages are counted. The conclusion rejects additional wages under the conditions described above. The amounts differ whenever either component is positive. -/
namespace Talmud.TheLastDinerAndTheWaitersWages
open Catalog

def words : List String := ["אמר", "רבינא", "ונותנין", "שכר", "דמים", "וצריך", "האחרון", "להוסיף", "דמים", "ולית", "הלכתא", "כוותיה:"]

abbrev surcharge354 (ravina : Bool) (shared alone : Nat) := if ravina then shared + alone else 0

theorem textualCase (s a : Nat) :
    ((words.drop 0).take 9 = ["אמר", "רבינא", "ונותנין", "שכר", "דמים", "וצריך", "האחרון", "להוסיף", "דמים"]) ∧
    (surcharge354 true s a - surcharge354 true s 0 = a) := by
  refine ⟨by decide, ?_⟩
  simp [surcharge354]

theorem consequence (s a : Nat) :
    ((words.drop 9).take 3 = ["ולית", "הלכתא", "כוותיה:"]) ∧
    (surcharge354 true s a ≠ surcharge354 false s a ↔ 0 < s ∨ 0 < a) := by
  refine ⟨by decide, ?_⟩
  simp [surcharge354] <;> omega

end Talmud.TheLastDinerAndTheWaitersWages
