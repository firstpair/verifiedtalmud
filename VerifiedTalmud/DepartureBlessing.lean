import VerifiedTalmud.Catalog

namespace Talmud.DepartureBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:1:14.
MODELING: Yohanan explicitly permits departure for road danger but leaves filial honor alone undecided. Eleazar takes a wish for safe return after a decision as authorization in this particular case. -/

def explicitLeave (p : Person) (danger : Prop) := p=«rabbi-yochanan-b-napacha» ∧ danger

def inferredLeave (p : Person) (danger : Prop) (decided : Prop) (blessed : Prop) := p=«rabbi-elazar-b-pedat» ∧ (danger ∨ (decided ∧ blessed))

theorem moreThanAnExpressAnswer (danger : Prop) (decided : Prop) (blessed : Prop) : inferredLeave «rabbi-elazar-b-pedat» danger decided blessed ∧ ¬explicitLeave «rabbi-yochanan-b-napacha» danger ↔ ¬danger ∧ decided ∧ blessed := by
  unfold explicitLeave inferredLeave at *
  grind

theorem generalizingFromThisJourney (danger : Prop) (decided : Prop) (blessed : Prop) (honorAlone : Prop) : (honorAlone ∨ inferredLeave «rabbi-elazar-b-pedat» danger decided blessed) ∧ ¬inferredLeave «rabbi-elazar-b-pedat» danger decided blessed ↔ honorAlone ∧ ¬danger ∧ (¬decided ∨ ¬blessed) := by
  unfold inferredLeave at *
  grind

end Talmud.DepartureBlessing
