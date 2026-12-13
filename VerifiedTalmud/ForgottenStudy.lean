import VerifiedTalmud.Catalog

namespace Talmud.ForgottenStudy
open Catalog

/- SOURCE: Yoma 38b:12.
MODELING: The two expositions attach different consequences to one lapse. Test taking both implications together without equating the outcomes. -/

def first (p : Person) (forgotten : Prop) (exile : Prop) := p=«rabbi-elazar-b-pedat» ∧ (forgotten → exile)

def second (p : Person) (forgotten : Prop) (demotion : Prop) := p=«rabbi-abahu» ∧ (forgotten → demotion)

theorem jointImplications (forgotten : Prop) (exile : Prop) (demotion : Prop) : first «rabbi-elazar-b-pedat» forgotten exile → second «rabbi-abahu» forgotten demotion → ¬(exile ∧ demotion) → ¬forgotten := by
  unfold first second at *
  grind

theorem unlicensedConverse  : first «rabbi-elazar-b-pedat» False True ∧ second «rabbi-abahu» False True := by
  unfold first second at *
  grind

end Talmud.ForgottenStudy
