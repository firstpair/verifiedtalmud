import VerifiedTalmud.Catalog

namespace Talmud.WordingPredictions
open Catalog

/- SOURCE: Menachot 21a:17.
MODELING: Model Abaye and Rava’s objections by the alternative verbal forms predicted for the mixing and building explanations. Leave the incomplete final proposal open. -/

def first (p : Person) (mixed : Prop) (firstForm : Prop) := p=abaye ∧ (mixed → firstForm)

def second (p : Person) (built : Prop) (secondForm : Prop) := p=rava ∧ (built → secondForm)

theorem doubleExclusion (mixed : Prop) (built : Prop) (firstForm : Prop) (secondForm : Prop) : first abaye mixed firstForm → second rava built secondForm → ¬firstForm → ¬secondForm → ¬mixed ∧ ¬built := by
  unfold first second at *
  grind

theorem nonexhaustion (mixed : Prop) (built : Prop) (firstForm : Prop) (secondForm : Prop) : first abaye mixed firstForm → second rava built secondForm → mixed ∨ built → firstForm ∨ secondForm := by
  unfold first second at *
  grind

end Talmud.WordingPredictions
