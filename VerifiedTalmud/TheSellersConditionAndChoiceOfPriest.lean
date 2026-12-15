import VerifiedTalmud.Catalog
/-! 134a:1. The objection quotes a baraita. Assume a different eligible priest exists and represent distinct people by numbers. Formalize the freedom of choice in the quoted objection only. -/
namespace Talmud.TheSellersConditionAndChoiceOfPriest
open Catalog

def words : List String := ["ורמינהו", "על", "מנת", "שהמתנות", "שלי", "נותן", "לכל", "כהן", "שירצה"]

abbrev allowed (priest : Nat → Prop) (recipient : Nat) := priest recipient

theorem textualCase (priest : Nat → Prop) (seller other : Nat) (eligible : priest other) (different : other ≠ seller) :
    ((words.drop 1).take 4 = ["על", "מנת", "שהמתנות", "שלי"]) ∧
    (∃ r, allowed priest r ∧ r ≠ seller) := by
  refine ⟨by decide, ?_⟩
  exact ⟨other, eligible, different⟩

theorem consequence (p : Nat → Prop) (a b : Nat) (ha : p a) (hb : p b) :
    ((words.drop 5).take 4 = ["נותן", "לכל", "כהן", "שירצה"]) ∧
    (allowed p a ∧ allowed p b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨ha, hb⟩

end Talmud.TheSellersConditionAndChoiceOfPriest
