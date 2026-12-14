import VerifiedTalmud.Catalog

namespace Talmud.WeighedGiftDeduction
open Catalog
set_option autoImplicit false

def balance (p : Person) (v g k : Nat) (w : Prop) := p=«rava» ∧ (g≤v ∧ (w ∧ k+g=v ∨ ¬w ∧ k=v))

theorem net (v g k l : Nat) (x : balance «rava» v g k True) (y : balance «rava» v g l False) : k≤l ∧ l-k=g := by
  unfold balance at *
  grind

theorem identify (v g k : Nat) (w : Prop) (x : balance «rava» v g k w) : (k<v ↔ w ∧ 0<g) := by
  unfold balance at *
  grind

end Talmud.WeighedGiftDeduction
