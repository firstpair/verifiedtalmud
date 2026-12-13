import VerifiedTalmud.Catalog

namespace Talmud.RelianceReplies
open Catalog

/- SOURCE: Yevamot 91b:11–12.
MODELING: Pappa considers relying on replies to the cited objections and then stops. Compare answering the objections with treating the replies as a sufficient basis for action. -/

def relianceReplies (p : Person) (objections : Prop) (answered : Prop) (reliable : Prop) := p=«rav-pappa» ∧ (¬objections ∨ (answered ∧ reliable))

theorem criterion (objections : Prop) (answered : Prop) : relianceReplies «rav-pappa» objections answered True ∧ ¬relianceReplies «rav-pappa» objections answered False ↔ objections ∧ answered := by
  unfold relianceReplies at *
  grind

theorem consequence (objections : Prop) (reliable : Prop) : ¬relianceReplies «rav-pappa» objections True reliable ↔ objections ∧ ¬reliable := by
  unfold relianceReplies at *
  grind

end Talmud.RelianceReplies
