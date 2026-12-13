import VerifiedTalmud.Catalog

namespace Talmud.DesignationEffects
open Catalog

/- SOURCE: Kiddushin 18b:3.
MODELING: Project Rabba bar Avuh’s dilemma onto inheritance and independent annulment. Full means marriage, otherwise betrothal alone. Assume the other conditions satisfied. -/

def alternatives (p : Person) (full : Prop) (inherit : Prop) (annul : Prop) := p=«rabbah-b-avuha» ∧ (inherit ↔ full) ∧ (annul ↔ full)

theorem linkedEffects (full : Prop) (inherit : Prop) (annul : Prop) : alternatives «rabbah-b-avuha» full inherit annul → (inherit ↔ annul) := by
  unfold alternatives at *
  grind

theorem diagnosticCases (inherit : Prop) (annul : Prop) : alternatives «rabbah-b-avuha» True inherit annul ∨ alternatives «rabbah-b-avuha» False inherit annul ↔ (inherit ↔ annul) := by
  unfold alternatives at *
  grind

end Talmud.DesignationEffects
