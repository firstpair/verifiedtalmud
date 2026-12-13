import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 11:5:2. Rabbi Avin assigns invalidation of both shares to Rabbi Yoḥanan and severability to Reish Lakish. Rabbi Mana leaves the assignment open.
MODEL: Follow the explicit assignment and compare support for the first recipient under one instrument or separate instruments.
-/
namespace Talmud.SingleInstrumentSeverance
open Catalog

def test (v : Person) (a b j : Prop) := a ∧ (v=«rabbi-shimon-b-lakish» ∨ v=«rabbi-yochanan-b-napacha» ∧ (¬j ∨ b))

theorem criterion (a b j : Prop) :
    test «rabbi-shimon-b-lakish» a b j ∧ ¬test «rabbi-yochanan-b-napacha» a b j ↔ a ∧ ¬b ∧ j := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yochanan-b-napacha» a b True ↔ test «rabbi-shimon-b-lakish» a b True) ∧ (test «rabbi-yochanan-b-napacha» b a True ↔ test «rabbi-shimon-b-lakish» b a True) ↔ (a ↔ b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SingleInstrumentSeverance
