import VerifiedTalmud.Catalog

namespace Talmud.OpenAssurance
open Catalog

/- SOURCE: Ketubot 70b:10–12.
MODELING: Compare Huna's open assurance of reimbursement with the explicit public instruction to write. Only the grammatical agency argument is represented. -/

def assurance (p : Person) (general : Prop) (directive : Prop) (promise : Prop) := p=«rav-huna» ∧ general ∧ promise ∧ ¬directive

def instruction (general : Prop) (directive : Prop) := general ∧ directive

theorem scopeInsufficient (general : Prop) (directive : Prop) (promise : Prop) : assurance «rav-huna» general directive promise → ¬instruction general directive ∧ general := by
  unfold assurance instruction at *
  grind

theorem forceOfTheVerb (general : Prop) (directive : Prop) (promise : Prop) : general → promise → (instruction general directive ↔ ¬assurance «rav-huna» general directive promise) := by
  unfold assurance instruction at *
  grind

end Talmud.OpenAssurance
