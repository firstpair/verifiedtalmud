import VerifiedTalmud.Catalog

namespace Talmud.ThreeGenerationPromise
open Catalog
set_option autoImplicit false

def continuity (p : Person) (f s g : Prop) (learn : Nat → Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f ∧ s ∧ g → ∀ n : Nat, 3≤n → learn n))

theorem test (f s g : Prop) (learn : Nat → Prop) (n : Nat) (h : continuity «rabbi-yochanan-b-napacha» f s g learn) (a : 3≤n) (t : ¬learn n) : ¬f ∨ ¬s ∨ ¬g := by
  unfold continuity at *
  grind

theorem shift (f s g : Prop) (learn : Nat → Prop) (k : Nat) (h : continuity «rabbi-yochanan-b-napacha» f s g learn) (a : f ∧ s ∧ g) : ∀ n : Nat, 3≤n → learn (k+n) := by
  unfold continuity at *
  grind

end Talmud.ThreeGenerationPromise
