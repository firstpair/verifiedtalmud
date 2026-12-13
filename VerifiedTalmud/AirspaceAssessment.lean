import VerifiedTalmud.Catalog

namespace Talmud.AirspaceAssessment
open Catalog

/- SOURCE: Bava Batra 7a:9–10.
MODELING: Interpret Rav Ashi's distinction as a valuation of listed materials only. Air is a hypothetical separate amount. Use nonnegative additive units to exhibit why a valuation alone proves no airspace right. -/

def valuation (p : Person) (bricks : Nat) (beams : Nat) (boards : Nat) (total : Nat) := p=«rav-ashi» ∧ total=bricks+beams+boards

def expanded (bricks : Nat) (beams : Nat) (boards : Nat) (air : Nat) (total : Nat) := total=bricks+beams+boards+air

theorem invisibleItem (bricks : Nat) (beams : Nat) (boards : Nat) (air : Nat) (total : Nat) : valuation «rav-ashi» bricks beams boards total → (expanded bricks beams boards air total ↔ air=0) := by
  unfold valuation expanded at *
  grind

theorem compensatingReduction (bricks : Nat) (beams boards air total revised : Nat) : valuation «rav-ashi» bricks beams boards total → expanded bricks beams revised air total → revised+air=boards ∧ air≤boards := by
  unfold valuation expanded at *
  grind

end Talmud.AirspaceAssessment
