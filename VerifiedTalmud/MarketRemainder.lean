import VerifiedTalmud.Catalog

namespace Talmud.MarketRemainder
open Catalog
set_option autoImplicit false

def bought (p : Person) (supply demand : Nat) :=
  if p = «rav-huna» then supply-demand else 0

theorem cleared (s d : Nat) :
    min s d + bought «rav-huna» s d = s := by
  simp [bought]
  omega

theorem displacement (s d k : Nat) :
    bought «rav-huna» s (d+k) + min k (s-d) = bought «rav-huna» s d := by
  simp [bought]
  omega

/- A hypothetical promise of all leftovers is tested against every
   customer demand level up to a stated upper bound. -/
theorem assured (stock bound promised : Nat) :
    (∀ d, d ≤ bound → promised ≤ bought «rav-huna» stock d) ↔
      promised = 0 ∨ promised + bound ≤ stock := by
  constructor
  · intro h
    have x := h bound (Nat.le_refl _)
    unfold bought at x
    simp at x
    omega
  · intro h d dmax
    simp [bought]
    omega

end Talmud.MarketRemainder
