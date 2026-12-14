import VerifiedTalmud.Catalog

namespace Talmud.ShechemRestitution
open Catalog

/- SOURCE: Sotah 13b:2–4.
MODELING: Model honor as strict priority levels for Joseph's burial, not literal head counts. Combine this with Hama's return-to-origin condition, keeping both independent. -/

def honor (p : Person) (family : Nat) (crowd : Nat) (leader : Nat) := p=«moses» ∧ family<crowd ∧ crowd<leader

def site (p : Person) (origin : Nat) (burial : Nat) := p=«rabbi-chami-b-chaninah» ∧ origin=burial

theorem twoComparisons (family : Nat) (crowd : Nat) (leader : Nat) : honor «moses» family crowd leader → family+2≤leader := by
  unfold honor at *
  grind

theorem changeOfAgent (family : Nat) (crowd : Nat) (leader : Nat) (origin : Nat) (burial : Nat) : honor «moses» family crowd leader → site «rabbi-chami-b-chaninah» origin burial → ∀ b : Nat, site «rabbi-chami-b-chaninah» origin b → b=burial ∧ family<crowd ∧ crowd≠leader := by
  unfold honor site at *
  grind

end Talmud.ShechemRestitution
