import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:3:1-2. Rabbi Shimon ben Elazar transmits the qualification that the teruma was separated unleavened and only later became leavened.
MODEL: Consider accidental consumption at Passover. Compare the case supporting restitution with a test based solely on the condition at consumption. Treat initial leaven and later change as separate histories, with no reversal.
-/
namespace Talmud.LaterLeaveningScope
open Catalog

def test (v w : Person) (i l : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-shimon-b-yehotsadak» ∧ (¬i ∧ (i ∨ l))

theorem criterion (i l : Prop) :
    (i ∨ l) ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-shimon-b-yehotsadak» i l ↔ i := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

theorem boundary (i l : Prop) (q : test «rabbi-shimon-b-elazar» «rabbi-shimon-b-yehotsadak» i l) :
    ¬test «rabbi-shimon-b-elazar» «rabbi-shimon-b-yehotsadak» l i ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-shimon-b-yehotsadak» i False ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-shimon-b-yehotsadak» True l := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

end Talmud.LaterLeaveningScope
