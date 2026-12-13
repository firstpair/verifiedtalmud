import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:7:6. Resh Lakish allows majority cancellation in the lost fig case. Yoḥanan agrees after the further separation or addition described.
MODEL: Keep the original majority fixed and ask only whether doubt is cancelled. Treat the two further actions as the stated exceptions.
-/
namespace Talmud.LostFigException
open Catalog

def test (v : Person) (separated added : Prop) := v=«rabbi-shimon-b-lakish» ∨ v=«rabbi-yochanan-b-napacha» ∧ (separated ∨ added)

theorem criterion (s a : Prop) :
    test «rabbi-shimon-b-lakish» s a ∧ ¬test «rabbi-yochanan-b-napacha» s a ↔ ¬s ∧ ¬a := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s a : Prop) :
    (test «rabbi-yochanan-b-napacha» s a ∧ ¬test «rabbi-yochanan-b-napacha» False a) ↔ s ∧ ¬a := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.LostFigException
