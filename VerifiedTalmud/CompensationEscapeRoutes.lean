import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 35b:6. Rav Mattana’s question under Resh Lakish’s reading is answered with two possible positions.
MODEL: Fix the disputed monetary obligation apart from the stated exemption. Track whether the competing liability applies and whether that liability excludes payment. Model possible routes around the exemption without identifying an actual dissenter.
-/
namespace Talmud.CompensationEscapeRoutes
open Catalog

def test (v : Person) (l e : Prop) := v=«rabbi-shimon-b-lakish» ∧ (¬(l ∧ e))

theorem criterion (l e : Prop) :
    test «rabbi-shimon-b-lakish» l e ∧ ¬test «rabbi-shimon-b-lakish» True e ↔ ¬l ∧ e := by
  simp [test] at * <;> grind

theorem boundary (l e : Prop) (h : test «rabbi-shimon-b-lakish» l e) :
    ¬test «rabbi-shimon-b-lakish» l True ↔ l ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.CompensationEscapeRoutes
