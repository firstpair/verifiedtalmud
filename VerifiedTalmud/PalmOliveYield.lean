import VerifiedTalmud.Catalog

namespace Talmud.PalmOliveYield
open Catalog

/- SOURCE: Bava Kamma 91b:17–18.
MODELING: Express annual yield in quarter-kav units. Compare Rav's palm threshold with the olive objection, holding economic exceptions outside this passage fixed. -/

def palm (p : Person) (crop : Nat) := p=rav ∧ 4≤crop

def olive (crop : Nat) := 1≤crop

theorem exceptionalProtection (crop : Nat) : olive crop ∧ ¬palm rav crop ↔ 1≤crop ∧ crop≤3 := by
  unfold palm olive at *
  grind

theorem additionalYield (crop : Nat) (added : Nat) : olive crop → ¬palm rav crop → 1≤4-crop ∧ 4-crop≤3 ∧ (palm rav (crop+added) ↔ 4-crop≤added) := by
  unfold palm olive at *
  grind

end Talmud.PalmOliveYield
