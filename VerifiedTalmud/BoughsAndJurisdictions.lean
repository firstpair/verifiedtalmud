import VerifiedTalmud.Catalog

namespace Talmud.BoughsAndJurisdictions
open Catalog

/- SOURCE: Makkot 12a:22.
MODELING: Use the quoted bough rule in two settings. Variables describe bough location relative to the respective boundaries. Do not complete the interrupted attribution. -/

def location (jerusalem : Prop) (refuge : Prop) (tithe : Prop) (city : Prop) := (tithe ↔ jerusalem) ∧ (city ↔ refuge)

theorem disagreeingOutcomes (jerusalem : Prop) (refuge : Prop) (tithe : Prop) (city : Prop) : location jerusalem refuge tithe city → (¬(tithe ↔ city) ↔ ¬(jerusalem ↔ refuge)) := by
  unfold location at *
  grind

theorem sharedCriterion (jerusalem : Prop) (refuge : Prop) : (∃ b : Prop, location jerusalem refuge b b) ↔ (jerusalem ↔ refuge) := by
  unfold location
  constructor
  · grind
  · intro h; exact ⟨jerusalem, by grind⟩

end Talmud.BoughsAndJurisdictions
