import VerifiedTalmud.Catalog
/-! 81a:5. The first flag collects the other qualifications. The proposed reading adds the priest’s ability to father children. The mishna allows the otherwise eligible wife of a priest infertile from birth to eat teruma. The proposed test differs from eligibility alone precisely here. -/
namespace Talmud.TerumaAndTheRejectedFertilityTest
open Catalog

def words : List String := ["גמ׳", "פשיטא", "מהו", "דתימא", "מוליד", "מאכיל", "שאינו", "מוליד", "אינו", "מאכיל", "קמ\"ל:"]

abbrev proposed285 (eligible fertile : Bool) := eligible && fertile

theorem textualCase (f : Bool) :
    ((words.drop 2).take 8 = ["מהו", "דתימא", "מוליד", "מאכיל", "שאינו", "מוליד", "אינו", "מאכיל"]) ∧
    (proposed285 true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e f : Bool) :
    ((words.drop 6).take 5 = ["שאינו", "מוליד", "אינו", "מאכיל", "קמ\"ל:"]) ∧
    (proposed285 e f ≠ e ↔ e = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.TerumaAndTheRejectedFertilityTest
