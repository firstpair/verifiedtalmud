import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:3:15. The opening report aligns ḥallah, the bread blessing and Passover fulfillment for tracta in opposite directions.
MODEL: Compare only the two initial bundles, leaving subsequent transmission variants separate.
-/
namespace Talmud.TractaConsequences
open Catalog

def test (v : Person) (challah blessing passover : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ challah ∧ blessing ∧ passover) ∨ (v=«rabbi-shimon-b-lakish» ∧ ¬challah ∧ ¬blessing ∧ ¬passover)

theorem criterion (c b p : Prop) :
    (test «rabbi-yochanan-b-napacha» c b p ∨ test «rabbi-shimon-b-lakish» c b p) ↔ (c ↔ b) ∧ (b ↔ p) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (c b p : Prop) (h : test «rabbi-yochanan-b-napacha» c b p ∨ test «rabbi-shimon-b-lakish» c b p) :
    ¬test «rabbi-yochanan-b-napacha» c (¬b) p ∧ ¬test «rabbi-shimon-b-lakish» c (¬b) p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TractaConsequences
