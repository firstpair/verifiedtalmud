import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:5. Rabbi Yohanan and Resh Lakish differ over undoing the deceased husband’s bond, but rejecting both marriages is treated separately.
MODEL: Compare the initial broad reading with the restrictive one. Include explicit rejection of both and the lifetime case as common routes. The timing objection is a separate challenge, not a quotation of Resh Lakish.
-/
namespace Talmud.RefusalTimingEffects
open Catalog

def test (v : Person) (d b : Prop) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish») ∧ (¬d ∨ b ∨ v=«rabbi-yochanan-b-napacha»)

theorem criterion (d b : Prop) :
    test «rabbi-yochanan-b-napacha» d b ∧ ¬test «rabbi-shimon-b-lakish» d b ↔ d ∧ ¬b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (d b : Prop) (q : ¬test «rabbi-shimon-b-lakish» d b) :
    test «rabbi-shimon-b-lakish» (¬d) b ∧ test «rabbi-shimon-b-lakish» d (¬b) ∧ test «rabbi-yochanan-b-napacha» d b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RefusalTimingEffects
