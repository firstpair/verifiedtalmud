import VerifiedTalmud.Catalog

namespace Talmud.TwoWitnessGroups
open Catalog

/- SOURCE: Eruvin 35b:13.
MODELING: Rabba and Yosef locate uncertainty in rival reports, measured against one evening boundary. Do not combine them as simultaneous findings of fact. -/

def reports (p : Person) (early late dusk : Nat) := (p=«rabbah-b-nachmani» ∨ p=«rav-yosef-b-chiyya») ∧ early<dusk ∧ dusk≤late

theorem distinctTimes (early : Nat) (late : Nat) (dusk : Nat) : reports «rabbah-b-nachmani» early late dusk ∨ reports «rav-yosef-b-chiyya» early late dusk → early+1≤late := by
  unfold reports at *
  grind

theorem possibleBoundary (early : Nat) (late : Nat) : (∃ d : Nat, reports «rabbah-b-nachmani» early late d ∧ reports «rav-yosef-b-chiyya» early late d) ↔ early<late := by
  unfold reports
  constructor
  · grind
  · intro h; exact ⟨late, by grind⟩

end Talmud.TwoWitnessGroups
