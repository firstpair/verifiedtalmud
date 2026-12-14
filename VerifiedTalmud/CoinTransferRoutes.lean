import VerifiedTalmud.Catalog

namespace Talmud.CoinTransferRoutes
open Catalog

/- SOURCE: Bava Metzia 46a:1–2.
MODELING: Limit the proposed alternatives to present coins, a cloth exchange when valid for coins and the land route. Assume land availability suffices for that last route. -/

def route (coins : Prop) (cloth : Prop) (land : Prop) (exchange : Prop) := coins ∨ (exchange ∧ cloth) ∨ land

theorem whenTheDisputeMatters (coins : Prop) (cloth : Prop) (land : Prop) (exchange : Prop) : ¬(route coins cloth land exchange ↔ route coins cloth land (¬exchange)) ↔ cloth ∧ ¬land ∧ ¬coins := by
  unfold route at *
  grind

theorem admittingExchange (coins : Prop) (cloth : Prop) (land : Prop) : ¬route coins cloth land True ↔ ¬coins ∧ ¬cloth ∧ ¬land := by
  unfold route at *
  grind

end Talmud.CoinTransferRoutes
