import VerifiedTalmud.Catalog

namespace Talmud.DerivedRestriction
open Catalog

/- SOURCE: Moed Katan 3b:2.
MODELING: Elazar distinguishes the derived prohibition of plowing from the specific exemption. Track legal categories only. -/

def view (p : Person) (prohibited : Prop) (sanction : Prop) := p=«rabbi-elazar-b-pedat» ∧ prohibited ∧ ¬sanction

theorem noAutomaticSanction (prohibited : Prop) (sanction : Prop) : view «rabbi-elazar-b-pedat» prohibited sanction → ¬(prohibited → sanction) := by
  unfold view at *
  grind

theorem converseFailure (prohibited : Prop) (sanction : Prop) : view «rabbi-elazar-b-pedat» prohibited sanction → (sanction → prohibited) ∧ ¬(¬sanction → ¬prohibited) := by
  unfold view at *
  grind

end Talmud.DerivedRestriction
