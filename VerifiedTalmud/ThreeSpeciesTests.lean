import VerifiedTalmud.Catalog

namespace Talmud.ThreeSpeciesTests
open Catalog

/- SOURCE: Chullin 102a:5–8.
MODELING: Limit to the three listed classes for the stated prohibition. Use the blood restriction as the broad test and assume all listed classes meet it. No personal identifier for unqualified Elazar. -/

def broad (blood : Prop) := blood

def middle (kosher : Prop) := kosher

def meir (p : Person) (kosher : Prop) (domestic : Prop) := p=«rabbi-meir» ∧ kosher ∧ domestic

theorem whereBroadAloneApplies (kosher : Prop) (domestic : Prop) (blood : Prop) : broad blood → (¬middle kosher ∧ ¬meir «rabbi-meir» kosher domestic ↔ ¬kosher) := by
  unfold broad middle meir at *
  grind

theorem whichRestrictionMatters (kosher : Prop) (domestic : Prop) (blood : Prop) : broad blood → ¬meir «rabbi-meir» kosher domestic → (middle kosher ↔ kosher ∧ ¬domestic) := by
  unfold broad middle meir at *
  grind

end Talmud.ThreeSpeciesTests
