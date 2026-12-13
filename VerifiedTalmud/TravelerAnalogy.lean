import VerifiedTalmud.Catalog

namespace Talmud.TravelerAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:1:3.
MODELING: Test extending Yehuda’s reported restriction to all disapproved journeys, as in the ensuing priest question. The broader scope is a hypothesis. -/

def narrow (p : Person) (overseas : Prop) (bar : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (overseas → bar)

def broad (contrary : Prop) (bar : Prop) := contrary → bar

theorem extensionCost (overseas : Prop) (contrary : Prop) (bar : Prop) : narrow «rabbi-yehudah-b-ilai» overseas bar → (¬broad contrary bar ↔ contrary ∧ ¬overseas ∧ ¬bar) := by
  unfold narrow broad at *
  grind

theorem subsumptionPremise (overseas : Prop) (contrary : Prop) (bar : Prop) : (overseas → contrary) → broad contrary bar → narrow «rabbi-yehudah-b-ilai» overseas bar := by
  unfold narrow broad at *
  grind

end Talmud.TravelerAnalogy
