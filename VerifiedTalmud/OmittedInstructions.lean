import VerifiedTalmud.Catalog

namespace Talmud.OmittedInstructions
open Catalog

/- SOURCE: Sanhedrin 29b:18–20.
MODELING: Distinguish Lakish's presumption of adulthood from the attempted extension to authorization. Treat knowledge of the disputed requirement as an explicit condition on the extension. -/

def ageRule (p : Person) (signed : Prop) (adult : Prop) := p=«rabbi-shimon-b-lakish» ∧ (signed → adult)

def extended (signed : Prop) (instructed : Prop) (expert : Prop) := expert ∧ signed → instructed

theorem limitsOfTheAnalogy (signed : Prop) (adult : Prop) (instructed : Prop) (expert : Prop) : ageRule «rabbi-shimon-b-lakish» signed adult → extended signed instructed expert → signed → ¬instructed → adult ∧ ¬expert := by
  unfold ageRule extended at *
  grind

theorem noAutomaticAuthority (signed : Prop) (adult : Prop) (expert : Prop) : signed → adult → ¬expert → ageRule «rabbi-shimon-b-lakish» signed adult ∧ extended signed True expert ∧ extended signed False expert := by
  unfold ageRule extended at *
  grind

end Talmud.OmittedInstructions
