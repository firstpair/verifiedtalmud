import VerifiedTalmud.Catalog

namespace Talmud.GardenProvenanceInterpretation
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:6:6.
MODELING: Distinguish Joshua ben Levi's named source instruction from the challenged legitimacy of ownership. Test an added provenance requirement. -/

def instruction (p : Person) (purchase : Prop) (named : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (purchase → named)

def stronger (purchase : Prop) (named : Prop) (legitimate : Prop) := purchase → named ∧ legitimate

theorem pointOfTheObjection (purchase : Prop) (named : Prop) (legitimate : Prop) : instruction «rabbi-yehoshua-b-levi» purchase named ∧ ¬stronger purchase named legitimate ↔ purchase ∧ named ∧ ¬legitimate := by
  unfold instruction stronger at *
  grind

theorem noAlternativeSource (legitimate : Prop) : ¬legitimate → ∀ n : Prop, ¬(instruction «rabbi-yehoshua-b-levi» True n ∧ stronger True n legitimate) := by
  unfold instruction stronger at *
  grind

end Talmud.GardenProvenanceInterpretation
