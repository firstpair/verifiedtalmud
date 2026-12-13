import VerifiedTalmud.Catalog

namespace Talmud.SaltSupports
open Catalog

/- SOURCE: Bava Batra 20b:5.
MODELING: In Rabba's proposed arrangement require both piles and beam. Model stability of each through the other as necessary support conditions, without asserting a physical law. -/

def supports (p : Person) (beam : Prop) (piles : Prop) (beamStable : Prop) (saltStable : Prop) := p=«rabbah-b-nachmani» ∧ (beamStable → beam ∧ piles ∧ saltStable) ∧ (saltStable → piles ∧ beam ∧ beamStable)

theorem coupledFailure (beam : Prop) (piles : Prop) (beamStable : Prop) (saltStable : Prop) : supports «rabbah-b-nachmani» beam piles beamStable saltStable → (¬beam ∨ ¬piles) → ¬beamStable ∧ ¬saltStable := by
  unfold supports at *
  grind

theorem circularDependence (beamStable : Prop) (saltStable : Prop) : supports «rabbah-b-nachmani» True True beamStable saltStable ↔ (beamStable ↔ saltStable) := by
  unfold supports at *
  grind

end Talmud.SaltSupports
