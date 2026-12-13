import VerifiedTalmud.Catalog

namespace Talmud.SupportingVerses
open Catalog

/- SOURCE: Berakhot 32a:2–3.
MODELING: Read Hama’s counterfactual collectively. Absence of all three grounds implies collapse, without inferring necessity of each ground. -/

def support (p : Person) (first : Prop) (clay : Prop) (heart : Prop) (stands : Prop) := p=«rabbi-chami-b-chaninah» ∧ (¬first ∧ ¬clay ∧ ¬heart → ¬stands)

theorem residualGround (first : Prop) (clay : Prop) (heart : Prop) (stands : Prop) : support «rabbi-chami-b-chaninah» first clay heart stands → stands → ¬first → ¬clay → heart := by
  unfold support at *
  grind

theorem noSeparateNecessity  : support «rabbi-chami-b-chaninah» False True False True ∧ ¬support «rabbi-chami-b-chaninah» False False False True := by
  unfold support at *
  grind

end Talmud.SupportingVerses
