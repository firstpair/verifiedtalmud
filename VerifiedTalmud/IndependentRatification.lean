import VerifiedTalmud.Catalog

namespace Talmud.IndependentRatification
open Catalog

/- SOURCE: Bava Batra 163b:1–2.
MODELING: In the described document class model Rav’s answer as requiring direct witness verification, with no automatic effect for the endorsement. Hold other conditions constant. -/

def answer (p : Person) (witnesses : Prop) (accepted : Prop) := p=rav ∧ (accepted ↔ witnesses)

def shortcut (witnesses : Prop) (endorsement : Prop) (accepted : Prop) := accepted ↔ witnesses ∨ endorsement

theorem exactDisagreement (witnesses : Prop) (endorsement : Prop) (accepted : Prop) : answer rav witnesses accepted → (¬shortcut witnesses endorsement accepted ↔ endorsement ∧ ¬witnesses) := by
  unfold answer shortcut at *
  grind

theorem endorsementCannotCompensate (witnesses : Prop) (endorsement : Prop) (accepted : Prop) : answer rav witnesses accepted → endorsement → ∀ b : Prop, answer rav witnesses b → (accepted ↔ b) := by
  unfold answer at *
  grind

end Talmud.IndependentRatification
