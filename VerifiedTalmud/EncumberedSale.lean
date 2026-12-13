import VerifiedTalmud.Catalog

namespace Talmud.EncumberedSale
open Catalog

/- SOURCE: Bava Batra 44a:7.
MODELING: Model Shmuel’s interest objection in a sale without warranty. Assume a creditor can collect only from the protected asset after other available resources are exhausted. -/

def encumberedSale (p : Person) (debt : Nat) (other : Nat) (asset : Nat) := p=«shmuel-(amora)» ∧ (other<debt ∧ 0<asset)

theorem criterion (debt : Nat) (other : Nat) (asset : Nat) (h : encumberedSale «shmuel-(amora)» debt other asset) (d : Nat) : ¬encumberedSale «shmuel-(amora)» debt (other+d) asset ↔ debt-other≤d := by
  unfold encumberedSale at *
  grind

theorem consequence (debt : Nat) (other : Nat) (asset : Nat) (k : Nat) : encumberedSale «shmuel-(amora)» (debt+k) (other+k) asset ↔ encumberedSale «shmuel-(amora)» debt other asset := by
  unfold encumberedSale at *
  grind

end Talmud.EncumberedSale
