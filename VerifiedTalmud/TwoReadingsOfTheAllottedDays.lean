import VerifiedTalmud.Catalog
/-! 49b:12. The dispute opens here. On 50a Rabbi Akiva reads fulfillment for the deserving as completion of the allotment, while the Sages allow an increase. For this comparison hold the initial allotment fixed. A reduced life, common to the accounts for lack of merit, falls outside both rewarded outcomes. -/
namespace Talmud.TwoReadingsOfTheAllottedDays
open Catalog

def words : List String := ["את", "מספר", "ימיך", "אמלא", "תנאי", "היא", "דתניא", "את", "מספר", "ימיך", "אמלא"]

abbrev complete942 (days actual : Nat) := actual = days
abbrev extend942 (days actual : Nat) := days < actual

theorem textualCase (d a : Nat) :
    ((words.drop 0).take 6 = ["את", "מספר", "ימיך", "אמלא", "תנאי", "היא"]) ∧
    (complete942 d a → ¬ extend942 d a) := by
  refine ⟨by decide, ?_⟩
  unfold complete942 extend942
  omega

theorem consequence (d a : Nat) :
    ((words.drop 6).take 5 = ["דתניא", "את", "מספר", "ימיך", "אמלא"]) ∧
    (complete942 d a ∨ extend942 d a ↔ d ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold complete942 extend942
  omega

end Talmud.TwoReadingsOfTheAllottedDays
