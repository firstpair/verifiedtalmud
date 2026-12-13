import VerifiedTalmud.Catalog

namespace Talmud.SquareRemedy
open Catalog
set_option autoImplicit false

def square (p : Person) (l w b : Nat) (a : Prop) := p=«rav-zera» ∧ (l=w ∧ (a ↔ b≥4))

theorem minimum (l w b : Nat) (a : Prop) (x : square «rav-zera» l w b a) : (¬a ↔ b≤3) ∧ (a → 4≤b) := by
  unfold square at *
  grind

theorem repair (l w b k : Nat) (a : Prop) (x : square «rav-zera» l w b a) : (square «rav-zera» w l (b+k) True ↔ 4-b≤k) := by
  unfold square at *
  grind

end Talmud.SquareRemedy
