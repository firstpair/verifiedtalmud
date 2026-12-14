import VerifiedTalmud.Catalog

namespace Talmud.InvertedVessel
open Catalog

/- SOURCE: Yoma 48a:2.
MODELING: Compare Mar bar Rav Ashi's two tests without choosing a ruling. Proper denotes normal placement within the vessel. -/

def simple (inside : Prop) := inside

def strictRule (inside : Prop) (proper : Prop) := inside ∧ proper

def caseRule (p : Person) (inside : Prop) (proper : Prop) := p=«mar-b-rav-ashi» ∧ inside ∧ ¬proper

theorem exactCounterexample (inside : Prop) (proper : Prop) : ¬(simple inside ↔ strictRule inside proper) ↔ caseRule «mar-b-rav-ashi» inside proper := by
  unfold simple strictRule caseRule at *
  grind

theorem repairingOrientation (inside : Prop) (proper : Prop) : caseRule «mar-b-rav-ashi» inside proper → ∀ b : Prop, (simple inside ∧ strictRule inside b ↔ b) := by
  unfold simple strictRule caseRule at *
  grind

end Talmud.InvertedVessel
