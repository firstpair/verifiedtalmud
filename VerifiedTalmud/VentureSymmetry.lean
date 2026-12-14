import VerifiedTalmud.Catalog

namespace Talmud.VentureSymmetry
open Catalog

/- SOURCE: Bava Metzia 69a:13–14.
MODELING: Compare two hypotheses for Pappa's responses to the partners, using the money rationale and the perception of favoritism. The second hearing challenges division without settling the further explanation. -/

def asset (p : Person) (money : Prop) := p=«rav-pappa» ∧ money

def bias (firstParty : Prop) := firstParty

theorem confounding (firstParty : Prop) (money : Prop) : (asset «rav-pappa» money ↔ bias firstParty) ↔ (money ↔ firstParty) := by
  unfold asset bias at *
  grind

theorem exchangingPositions (firstParty : Prop) (money : Prop) : (asset «rav-pappa» money ↔ bias firstParty) → ¬(asset «rav-pappa» money ↔ bias (¬firstParty)) := by
  unfold asset bias at *
  grind

end Talmud.VentureSymmetry
