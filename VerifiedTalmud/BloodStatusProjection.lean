import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 41b:5-6. Resh Lakish links the ritual status of the woman to that of the blood, while Rabbi Yohanan requires the specified route.
MODEL: Fix the exceptional route in question. Compare a linked decision with the view keeping the woman pure regardless of the blood ruling.
-/
namespace Talmud.BloodStatusProjection
open Catalog

def test (v : Person) (b p : Prop) := v=«rabbi-shimon-b-lakish» ∧ (b ↔ p) ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬p

theorem criterion (b p : Prop) :
    test «rabbi-shimon-b-lakish» b p ∧ test «rabbi-yochanan-b-napacha» b p ↔ ¬b ∧ ¬p := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b : Prop) :
    test «rabbi-shimon-b-lakish» b True ∧ test «rabbi-yochanan-b-napacha» b False ↔ b := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.BloodStatusProjection
