import VerifiedTalmud.Catalog

namespace Talmud.HebronOutskirts
open Catalog

/- SOURCE: Makkot 10a:5.
MODELING: Model Abaye's distinction between the urban core and associated lands. The field and courtyards exhaust the modeled grant. Use town as the refuge designation. -/

def division (p : Person) (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) := p=abaye ∧ (calebGrant ↔ field ∨ courts) ∧ (refuge ↔ town)

def separate (town : Prop) (field : Prop) (courts : Prop) := ¬(town ∧ field) ∧ ¬(town ∧ courts)

theorem resolutionOfTheTension (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) : division abaye town field courts calebGrant refuge → (¬(calebGrant ∧ refuge) ↔ separate town field courts) := by
  unfold division separate at *
  grind

theorem extentOfDesignation (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) : division abaye town field courts calebGrant refuge → separate town field courts → town ∨ field ∨ courts → (¬calebGrant ↔ refuge) := by
  unfold division separate at *
  grind

end Talmud.HebronOutskirts
