import VerifiedTalmud.Catalog

namespace Talmud.MarketInstructions
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 2:1:4.
MODELING: Compare a direction to store with permission to eat now. Raw and market mean customary raw consumption and customary eating in the market. Apply the three listed overrides. -/

def treated (large : Prop) (raw : Prop) (market : Prop) (store : Prop) := store ∨ large ∨ ¬raw ∨ ¬market

theorem whenWordingMatters (large : Prop) (raw : Prop) (market : Prop) : ¬(treated large raw market True ↔ treated large raw market False) ↔ ¬large ∧ raw ∧ market := by
  unfold treated at *
  grind

theorem reversingThePresumption (large : Prop) (raw : Prop) (market : Prop) (store : Prop) : ¬store → ¬large → raw → (treated large raw market store ↔ ¬market) := by
  unfold treated at *
  grind

end Talmud.MarketInstructions
