import VerifiedTalmud.Catalog

namespace Talmud.PriceParitySign
open Catalog

/- SOURCE: Sanhedrin 98a:4.
MODELING: Model three prices in Shmuel's interpretation of equal rates. Treat equality as necessary and leave the coming itself outside the numerical test. -/

def consistent (p : Person) (wheat : Nat) (oil : Nat) (wine : Nat) := p=«shmuel-(amora)» ∧ wheat=oil ∧ oil=wine

theorem unequalPair (oil : Nat) (wine : Nat) : oil<wine → ∀ n, ¬consistent «shmuel-(amora)» n oil wine := by
  unfold consistent at *
  grind

theorem singleCorrection (wheat : Nat) (oil : Nat) (wine : Nat) : wheat=wine → (consistent «shmuel-(amora)» wheat oil wine ↔ oil=wine) := by
  unfold consistent at *
  grind

end Talmud.PriceParitySign
