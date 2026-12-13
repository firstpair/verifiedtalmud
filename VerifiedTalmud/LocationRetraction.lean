import VerifiedTalmud.Catalog

namespace Talmud.LocationRetraction
open Catalog

/- SOURCE: Menachot 79a:10–12.
MODELING: Separate the agreed time-only case from the place case before and after Rabba’s retraction. -/

def initial (p : Person) (place : Prop) (timeOnly : Prop) (descends : Prop) := p=«rabbah-b-nachmani» ∧ (place ∨ timeOnly → ¬descends)

def finalRule (p : Person) (place : Prop) (timeOnly : Prop) (descends : Prop) := p=rava ∧ (place → descends) ∧ (timeOnly → ¬descends)

theorem conflictPoint (place : Prop) (timeOnly : Prop) (descends : Prop) : initial «rabbah-b-nachmani» place timeOnly descends → finalRule rava place timeOnly descends → ¬place := by
  unfold initial finalRule at *
  grind

theorem stableCases (place : Prop) (timeOnly : Prop) (descends : Prop) : ¬place → (initial «rabbah-b-nachmani» place timeOnly descends ↔ finalRule rava place timeOnly descends) := by
  unfold initial finalRule at *
  grind

end Talmud.LocationRetraction
