import VerifiedTalmud.Catalog

namespace Talmud.ContractBoundaries
open Catalog
set_option autoImplicit false

def months (p : Person) (a b : Nat) (c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((c ∧ a=2 ∧ b=3) ∨ (¬c ∧ a=2 ∧ b=1))

theorem direction (a b : Nat) (c : Prop) (x : months «rabbi-yehudah-b-ilai» a b c) : (a<b ↔ c) ∧ (a>b ↔ ¬c) := by
  unfold months at *
  grind

theorem span (a b : Nat) (c : Prop) (x : months «rabbi-yehudah-b-ilai» a b c) : (a+1=b ∨ b+1=a) ∧ a≠b := by
  unfold months at *
  grind

end Talmud.ContractBoundaries
