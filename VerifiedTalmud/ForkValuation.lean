import VerifiedTalmud.Catalog

namespace Talmud.ForkValuation
open Catalog

/- SOURCE: Sanhedrin 14b:10.
MODELING: Use available panel sizes and permit choice of a subpanel. Leave the generation of Eliezer ben Jacob open. -/

def ordinary (available : Nat) := 3≤available

def strictRule (available : Nat) := 10≤available

theorem disputedCapacity (available : Nat) : ordinary available ∧ ¬strictRule available ↔ 3≤available ∧ available≤9 := by
  unfold ordinary strictRule at *
  grind

theorem deficit (available : Nat) (extra : Nat) : ordinary available → ¬strictRule available → 10-available≤7 ∧ (strictRule (available+extra) ↔ 10-available≤extra) := by
  unfold ordinary strictRule at *
  grind

end Talmud.ForkValuation
