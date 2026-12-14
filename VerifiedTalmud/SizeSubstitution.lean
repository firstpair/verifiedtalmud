import VerifiedTalmud.Catalog

namespace Talmud.SizeSubstitution
open Catalog

/- SOURCE: Menachot 107b:11–14.
MODELING: Compare Rabbi with the Rabbis on the ordered two-size scale, holding all other specifications constant. Treat equal size as satisfying this test only. -/

def exactSize (p : Person) (promised : Nat) (actual : Nat) := p=rabi ∧ actual=promised

def atLeast (promised : Nat) (actual : Nat) := promised≤actual

theorem onlyUpward (promised : Nat) (actual : Nat) : ¬(exactSize rabi promised actual ↔ atLeast promised actual) ↔ promised<actual := by
  unfold exactSize atLeast at *
  grind

theorem composition (promised : Nat) (actual : Nat) : atLeast promised actual → ∀ n : Nat, atLeast actual n → (exactSize rabi promised n ↔ exactSize rabi promised actual ∧ exactSize rabi actual n) := by
  unfold exactSize atLeast at *
  grind

end Talmud.SizeSubstitution
