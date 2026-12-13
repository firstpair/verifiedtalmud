import VerifiedTalmud.Catalog

namespace Talmud.CaskMargin
open Catalog

/- SOURCE: Bava Metzia 40b:1–3.
MODELING: Price barrel, sediment and labor in equivalent pitcher units. Apply Samuel’s ceiling as the discussion does, using eight units for one sixth. Retain costs on the right to avoid truncated losses. -/

def withinCap (p : Person) (extras costs : Nat) := p=«shmuel-(amora)» ∧ 12+extras ≤ 8+costs

theorem needed (e c : Nat) : withinCap «shmuel-(amora)» e c ↔ e+4≤c := by
  unfold withinCap at *
  grind

theorem cancel (e c k : Nat) : withinCap «shmuel-(amora)» (e+k) (c+k) ↔ withinCap «shmuel-(amora)» e c := by
  unfold withinCap at *
  grind

end Talmud.CaskMargin
