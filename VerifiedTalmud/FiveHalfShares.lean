import VerifiedTalmud.Catalog

namespace Talmud.FiveHalfShares
open Catalog

/- SOURCE: Bava Kamma 71b:17–19.
MODELING: Use the next morning's five half-units interpretation with an evenly divisible assessed value. Compare with the complete fivefold sum, leaving procedure aside. -/

def account (value : Nat) (half : Nat) (due : Nat) := value=2*half ∧ due=5*half

theorem proportionalLiability (value : Nat) (half : Nat) (due : Nat) : account value half due → 2*due=5*value := by
  unfold account at *
  grind

theorem boundsOfTheShare (value : Nat) (half : Nat) (due : Nat) : account value half due → value>0 → 2*value<due ∧ due<3*value := by
  unfold account at *
  grind

end Talmud.FiveHalfShares
