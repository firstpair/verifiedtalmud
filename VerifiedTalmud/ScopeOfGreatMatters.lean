import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfGreatMatters
open Catalog

/- SOURCE: Sanhedrin 16a:14–15.
MODELING: Use Abaye’s inference about ordinary property matters. The separately queried ox case is marked exceptional and left unresolved. Test the rejected broad reading on the judicial venue only. -/

def ordinary (p : Person) (monetary : Prop) (exceptional : Prop) (greatCourt : Prop) := p=abaye ∧ (monetary ∧ ¬exceptional → ¬greatCourt)

def broad (monetary : Prop) (greatCourt : Prop) := monetary → greatCourt

theorem conflictBoundary (monetary : Prop) (exceptional : Prop) (greatCourt : Prop) : monetary → ¬exceptional → ¬(ordinary abaye monetary exceptional greatCourt ∧ broad monetary greatCourt) := by
  unfold ordinary broad at *
  grind

theorem questionStaysOpen (monetary : Prop) (exceptional : Prop) : monetary → (ordinary abaye monetary exceptional True ∧ ordinary abaye monetary exceptional False ↔ exceptional) := by
  unfold ordinary at *
  grind

end Talmud.ScopeOfGreatMatters
