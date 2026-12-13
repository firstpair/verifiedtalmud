import VerifiedTalmud.Catalog

namespace Talmud.BalaamWindow
open Catalog
set_option autoImplicit false

def opportunity (p : Person) (anger : Nat → Prop) (a b : Nat) := p=«balaam» ∧ (∃ d : Nat, a≤d ∧ d≤b ∧ anger d)

theorem closed (anger : Nat → Prop) (a b : Nat) (h : ∀ d : Nat, a≤d → d≤b → ¬anger d) : ¬opportunity «balaam» anger a b := by
  unfold opportunity at *
  grind

theorem subinterval (anger : Nat → Prop) (a b i j : Nat) (h : ¬opportunity «balaam» anger a b) (x : a≤i) (y : j≤b) : ¬opportunity «balaam» anger i j := by
  unfold opportunity at *
  grind

end Talmud.BalaamWindow
