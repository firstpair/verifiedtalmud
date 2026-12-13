import VerifiedTalmud.Catalog

namespace Talmud.GroundAndVessel
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 15:2:3.
MODELING: Compare the scope in the agreement with Meir. Limited marks the single activity admitted even in the restrictive case. Restrict to the listed activities and days. -/

def comparison (p : Person) (vessel : Prop) (sabbath : Prop) (limited : Prop) (allowed : Prop) := p=«rabbi-meir» ∧ (allowed ↔ vessel ∨ ¬sabbath ∨ limited)

def domainOnly (vessel : Prop) (sabbath : Prop) (allowed : Prop) := allowed ↔ vessel ∨ ¬sabbath

theorem distinctException (vessel : Prop) (sabbath : Prop) (limited : Prop) (allowed : Prop) : comparison «rabbi-meir» vessel sabbath limited allowed → (¬domainOnly vessel sabbath allowed ↔ limited ∧ sabbath ∧ ¬vessel) := by
  unfold comparison domainOnly at *
  grind

theorem negativeEvidence (vessel : Prop) (sabbath : Prop) (limited : Prop) (allowed : Prop) : comparison «rabbi-meir» vessel sabbath limited allowed → ¬allowed → ¬vessel ∧ sabbath ∧ ¬limited := by
  unfold comparison at *
  grind

end Talmud.GroundAndVessel
