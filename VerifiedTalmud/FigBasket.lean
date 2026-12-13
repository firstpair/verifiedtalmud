import VerifiedTalmud.Catalog

namespace Talmud.FigBasket
open Catalog

/- SOURCE: Eruvin 32a:9–11.
MODELING: A specified basket from a trusted owner. Test when the recipient must still tithe, holding all other qualifications fixed. Use a separate independent confirmation as a control. -/

def requiresAction (p : Person) (trusted : Prop) (confirmed : Prop) :=
 (p=rabi ∧ (¬trusted ∧ ¬confirmed)) ∨ (p=«rabban-shimon-b-gamliel-(ii)» ∧ (¬confirmed))

theorem contrast (trusted : Prop) (confirmed : Prop) : requiresAction «rabban-shimon-b-gamliel-(ii)» trusted confirmed ∧ ¬requiresAction rabi trusted confirmed ↔ trusted ∧ ¬confirmed := by
  have ne : rabi ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold requiresAction; grind

theorem intersection (trusted : Prop) (confirmed : Prop) : confirmed → ¬requiresAction rabi trusted confirmed ∧ ¬requiresAction «rabban-shimon-b-gamliel-(ii)» trusted confirmed := by
  have ne : rabi ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold requiresAction; grind

end Talmud.FigBasket
