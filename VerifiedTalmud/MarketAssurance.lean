import VerifiedTalmud.Catalog

namespace Talmud.MarketAssurance
open Catalog

/- SOURCE: Bava Metzia 63b:6–9.
MODELING: Treat appearing at the granary and explicit market reassurance as two sufficient signals under Ashi's explanation, not as completion of an acquisition. -/

def signal (p : Person) (granary : Prop) (market : Prop) (relies : Prop) := p=«rav-ashi» ∧ ((granary ∨ market) → relies)

def venue (granary : Prop) (relies : Prop) := relies → granary

theorem counterexampleToVenueNecessity (granary : Prop) (market : Prop) (relies : Prop) : signal «rav-ashi» granary market relies → market → ¬granary → relies ∧ ¬venue granary relies := by
  unfold signal venue at *
  grind

theorem residualUncertainty (granary : Prop) (market : Prop) : signal «rav-ashi» granary market True ∧ signal «rav-ashi» granary market False ↔ ¬granary ∧ ¬market := by
  unfold signal at *
  grind

end Talmud.MarketAssurance
