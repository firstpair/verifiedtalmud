import VerifiedTalmud.Catalog

namespace Talmud.LampQuestions
open Catalog

/- SOURCE: Shabbat 22b:2–3.
MODELING: Compare Sheshet’s objection from the fixed lamps with Pappa’s answer using extended wicks. Distinguish the indirect-lighting objection from the loss-of-strength objection, which the text leaves standing. -/

def objection (account : Person) (weakening : Prop) :=
  weakening ∨ account=«rav-sheshet»

theorem difference (w : Prop) : (objection «rav-sheshet» w ∧ ¬objection «rav-pappa» w) ↔ ¬w := by
  have h : «rav-pappa» ≠ «rav-sheshet» := by decide
  unfold objection; grind

theorem residual (w i : Prop) : ((w ∧ objection «rav-pappa» True) ∨ (i ∧ objection «rav-pappa» False)) ↔ w := by
  have h : «rav-pappa» ≠ «rav-sheshet» := by decide
  unfold objection; grind

end Talmud.LampQuestions
