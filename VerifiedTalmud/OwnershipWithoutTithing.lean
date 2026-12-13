import VerifiedTalmud.Catalog

namespace Talmud.OwnershipWithoutTithing
open Catalog

/- SOURCE: Bekhorot 53b:6–7.
MODELING: Test the initial ownership explanation against Yose the Galilean's lesser sancta and the stated absence of animal tithe on consecrated animals. -/

def property (p : Person) (lesser : Prop) (owned : Prop) := p=«rabbi-yose-hagelili» ∧ (lesser → owned)

def exclusion (lesser : Prop) (tithe : Prop) := lesser → ¬tithe

theorem counterexampleToSufficiency (lesser : Prop) (owned : Prop) (tithe : Prop) : property «rabbi-yose-hagelili» lesser owned → exclusion lesser tithe → lesser → ¬(owned → tithe) := by
  unfold property exclusion at *
  grind

theorem necessityCanSurvive (lesser : Prop) (owned : Prop) (tithe : Prop) : property «rabbi-yose-hagelili» lesser owned → exclusion lesser tithe → lesser → (tithe → owned) ∧ ¬(owned ↔ tithe) := by
  unfold property exclusion at *
  grind

end Talmud.OwnershipWithoutTithing
