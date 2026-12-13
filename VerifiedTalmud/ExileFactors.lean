import VerifiedTalmud.Catalog

namespace Talmud.ExileFactors
open Catalog

/- SOURCE: Sanhedrin 97b:4–7.
MODELING: Compare the English witness’s explicit expansions of two rejected interpretations in half-units. The Hebrew cites the verses without quantifying the Egyptian base. No date is forecast. -/

def scales (p : Person) (base : Nat) (first : Nat) (second : Nat) := p=«rabbi-simlai» ∧ first=7*base ∧ second=6*base

theorem gap (base : Nat) (first : Nat) (second : Nat) : scales «rabbi-simlai» base first second → first-second=base := by
  unfold scales at *
  grind

theorem noncoincidence (base : Nat) (first : Nat) (second : Nat) : scales «rabbi-simlai» base first second → (first=second ↔ base=0) := by
  unfold scales at *
  grind

end Talmud.ExileFactors
