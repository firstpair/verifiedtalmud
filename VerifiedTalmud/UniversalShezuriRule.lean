import VerifiedTalmud.Catalog

namespace Talmud.UniversalShezuriRule
open Catalog

/- SOURCE: Menachot 31a:9–10.
MODELING: Interpret Pappa's affirmative answer as including the mixture within the received general ruling. No conclusion is drawn about unreported cases. -/

def general (taught : Prop) (followed : Prop) := taught → followed

def answer (p : Person) (taught : Prop) (mixed : Prop) := p=«rav-pappa» ∧ (mixed → taught)

theorem noNeedForAnException (taught : Prop) (followed : Prop) (mixed : Prop) : general taught followed → answer «rav-pappa» taught mixed → mixed → followed := by
  unfold general answer at *
  grind

theorem sourceOfAContraryDecision (taught : Prop) (followed : Prop) (mixed : Prop) : general taught followed → mixed → ¬followed → ¬taught ∧ ¬answer «rav-pappa» taught mixed := by
  unfold general answer at *
  grind

end Talmud.UniversalShezuriRule
