import VerifiedTalmud.Catalog

namespace Talmud.FistfulMeasure
open Catalog
set_option autoImplicit false

def enough (p : Person) (o n : Nat) := p=«rabbi-yirmeyah» ∧ (o≤n)

theorem margin (o h n : Nat)  : (enough «rabbi-yirmeyah» o n ∧ ¬ enough «rabbi-yirmeyah» h n) ↔ o≤n ∧ n<h := by
  unfold enough at *
  grind

theorem reverse (o h : Nat) (x : o<h) : (∀ n, enough «rabbi-yirmeyah» h n → enough «rabbi-yirmeyah» o n) ∧ ¬(∀ n, enough «rabbi-yirmeyah» o n → enough «rabbi-yirmeyah» h n) := by
  unfold enough
  constructor
  · intro n a
    grind
  · intro y
    specialize y o
    grind

end Talmud.FistfulMeasure
