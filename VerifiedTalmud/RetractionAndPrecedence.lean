import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 77a:2-4. Rabbi Yoḥanan retracts in favor of Reish Lakish, answering an objection based on the three exceptions.
MODEL: Compare the outcomes by opinion of origin. A retraction removes a live dispute. Use the usual precedence only for the remaining disputes.
-/
namespace Talmud.RetractionAndPrecedence
open Catalog

def test (v : Person) (exception retracted : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ ¬exception ∧ ¬retracted) ∨ (v=«rabbi-shimon-b-lakish» ∧ (exception ∨ retracted))

theorem criterion (e r : Prop) :
    (test «rabbi-shimon-b-lakish» e r ∧ ¬test «rabbi-shimon-b-lakish» e False) ↔ ¬e ∧ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (e r : Prop) :
    (test «rabbi-shimon-b-lakish» e r ↔ ¬test «rabbi-yochanan-b-napacha» e r) ∧ (test «rabbi-yochanan-b-napacha» e r ↔ ¬test «rabbi-shimon-b-lakish» e r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RetractionAndPrecedence
