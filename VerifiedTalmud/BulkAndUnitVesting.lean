import VerifiedTalmud.Catalog

namespace Talmud.BulkAndUnitVesting
open Catalog

/- SOURCE: Bava Batra 106b:9.
MODELING: Compare the quoted joint ruling of Rav and Shmuel for a thirty-seah kor. Measured counts complete units, so the final unit still in progress gives twenty-nine. -/

def bulk (p : Person) (measured : Nat) (vested : Nat) := p=rav ∧ measured≤30 ∧ ((measured<30 ∧ vested=0) ∨ (measured=30 ∧ vested=30))

def each (p : Person) (measured : Nat) (vested : Nat) := p=«shmuel-(amora)» ∧ measured≤30 ∧ vested=measured

theorem commonVesting (measured : Nat) (vested : Nat) : each «shmuel-(amora)» measured vested → (bulk rav measured vested ↔ measured=0 ∨ measured=30) := by
  unfold bulk each at *
  grind

theorem maximumDiscrepancy (measured : Nat) (vested : Nat) : bulk rav measured vested → measured<30 → ∀ u, each «shmuel-(amora)» measured u → u-vested≤29 ∧ (u-vested=29 ↔ measured=29) := by
  unfold bulk each at *
  grind

end Talmud.BulkAndUnitVesting
