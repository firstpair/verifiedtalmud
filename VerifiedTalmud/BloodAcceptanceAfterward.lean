import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 104a:7-9. Rabbi Eliezer and Rabbi Joshua differ about proceeding after disqualification while accepting the outcome after the fact.
MODEL: Distinguish acting prospectively from recognition after performance. Test the proposal to extend retrospective acceptance to protect against loss of hides, without deciding the proposal.
-/
namespace Talmud.BloodAcceptanceAfterward
open Catalog

def test (v : Person) (d l x : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (d ∨ l ∧ x)

theorem criterion (d l x : Prop) :
    test «rabbi-eliezer-b-hyrcanus» d l x ∧ ¬test «rabbi-yehoshua-b-hananyah» d l x ↔ ¬d ∧ (¬l ∨ ¬x) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (d l : Prop) :
    test «rabbi-yehoshua-b-hananyah» d l True ∧ ¬test «rabbi-yehoshua-b-hananyah» d l False ↔ ¬d ∧ l := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.BloodAcceptanceAfterward
