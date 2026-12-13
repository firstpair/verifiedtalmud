import VerifiedTalmud.Catalog

namespace Talmud.UniversalLetters
open Catalog
set_option autoImplicit false

def writes (p : Person) (n : Nat) (w : Nat → Prop) := p=«rabbi-meir» ∧ (∀ i, i<n → w i)

theorem coverage (n g : Nat) (w : Nat → Prop) (x : writes «rabbi-meir» n w) (y : g<n) : w g ∧ ¬(∃ i, i<n ∧ ¬w i) := by
  unfold writes at *
  grind

theorem privacy (n g k : Nat) (w : Nat → Prop) (x : writes «rabbi-meir» n w) (y : g<n) (z : k<n) (u : g≠k) : w g ∧ w k ∧ ¬(∀ i, i<n → w i → i=g) := by
  refine ⟨x.2 g y, x.2 k z, ?_⟩
  exact fun f => u (f k z (x.2 k z)).symm

end Talmud.UniversalLetters
