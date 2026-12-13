import VerifiedTalmud.Catalog

namespace Talmud.AttributionBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:2:4.
MODELING: Use Yohanan's attribution of the disputed Tamid order to Simeon of Mitzpeh and Jacob bar Aha's qualification. Whole means every teaching receives this attribution, exceptional means at least one falls outside it. -/

def source (p : Person) (orderClaim : Prop) := p=«rabbi-yochanan-b-napacha» ∧ orderClaim

def totalClaim (orderClaim : Prop) (whole : Prop) (exceptional : Prop) := whole → orderClaim ∧ ¬exceptional

theorem localAttributionSurvives (orderClaim : Prop) (whole : Prop) (exceptional : Prop) : source «rabbi-yochanan-b-napacha» orderClaim → totalClaim orderClaim whole exceptional → exceptional → ¬whole ∧ ¬(orderClaim → whole) := by
  unfold source totalClaim at *
  grind

theorem missingConverse (orderClaim : Prop) (exceptional : Prop) : source «rabbi-yochanan-b-napacha» orderClaim → ¬exceptional → totalClaim orderClaim True exceptional ∧ totalClaim orderClaim False exceptional := by
  unfold source totalClaim at *
  grind

end Talmud.AttributionBoundary
