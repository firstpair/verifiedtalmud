import VerifiedTalmud.Catalog

namespace Talmud.BlessingDependence
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:12.
MODELING: Rav’s shared loaf and Joshua ben Levi’s individual cups. Compare the two contextual conditionals at a single proposed tasting. -/

def waitRule (p : Person) (shared : Prop) (tasted : Prop) (mayTaste : Prop) := p=rav ∧ (shared → ¬tasted → ¬mayTaste)

def allowRule (p : Person) (individual : Prop) (mayTaste : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (individual → mayTaste)

theorem clashCondition (shared : Prop) (individual : Prop) (tasted : Prop) (mayTaste : Prop) : waitRule rav shared tasted mayTaste → allowRule «rabbi-yehoshua-b-levi» individual mayTaste → ¬tasted → ¬(shared ∧ individual) := by
  unfold waitRule allowRule at *
  grind

theorem coherentDivision (shared : Prop) (individual : Prop) (tasted : Prop) : ¬(shared ∧ individual) → waitRule rav shared tasted individual ∧ allowRule «rabbi-yehoshua-b-levi» individual individual := by
  unfold waitRule allowRule at *
  grind

end Talmud.BlessingDependence
