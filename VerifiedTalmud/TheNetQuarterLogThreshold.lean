import VerifiedTalmud.Catalog
/-! 101a:1. Express the positive value of the quarter-log and processing costs in the same units per se’a of olives. The preceding page supplies the threshold. At equality before costs, any positive expense leaves the net yield short. -/
namespace Talmud.TheNetQuarterLogThreshold
open Catalog

def words : List String := ["חוץ", "מן", "ההוצאה:"]

abbrev qualifies549 (gross expense threshold : Nat) := threshold ≤ gross - expense

theorem textualCase (g e t : Nat) :
    ((words.drop 0).take 3 = ["חוץ", "מן", "ההוצאה:"]) ∧
    (0 < t → (qualifies549 g e t ↔ e+t ≤ g)) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies549
  omega

theorem consequence (t e : Nat) :
    ((words.drop 0).take 3 = ["חוץ", "מן", "ההוצאה:"]) ∧
    (0 < t → 0 < e → ¬ qualifies549 t e t) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies549
  omega

end Talmud.TheNetQuarterLogThreshold
