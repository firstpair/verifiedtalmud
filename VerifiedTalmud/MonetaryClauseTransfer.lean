import VerifiedTalmud.Catalog

namespace Talmud.MonetaryClauseTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:5:5.
MODELING: The clause sends everything of hers to her father if she dies childless. Restrict the accounting to this clause in a combined inventory. Outside assets are included only as a comparison. -/

def transfer (ownAssets : Nat) (returned : Nat) (dies : Prop) (children : Prop) := (dies ∧ ¬children ∧ returned=ownAssets) ∨ ((¬dies ∨ children) ∧ returned=0)

theorem protectedRemainder (ownAssets : Nat) (otherAssets : Nat) (returned : Nat) (dies : Prop) (children : Prop) : transfer ownAssets returned dies children → 0<returned → ownAssets+otherAssets-returned=otherAssets ∧ dies ∧ ¬children := by
  unfold transfer at *
  grind

theorem inferringTrigger (ownAssets : Nat) (returned : Nat) (dies : Prop) (children : Prop) : transfer ownAssets returned dies children → 0<ownAssets → (returned=0 ↔ ¬dies ∨ children) := by
  unfold transfer at *
  grind

end Talmud.MonetaryClauseTransfer
