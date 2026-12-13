import VerifiedTalmud.Catalog

namespace Talmud.ProtestTransit
open Catalog
set_option autoImplicit false

def interval (p : Person) (a b c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ a+b+c≤3

theorem unique (a b c : Nat) (h : interval «rabbi-yehudah-b-ilai» a b c) (x : 0<a) (y : 0<b) (z : 0<c) : a=1 ∧ b=1 ∧ c=1 := by
  unfold interval at *
  grind

theorem delay (b c : Nat) (h : interval «rabbi-yehudah-b-ilai» 1 b c) (d : Nat) : interval «rabbi-yehudah-b-ilai» 1 (b+d) c ↔ d≤2-(b+c) := by
  unfold interval at *
  grind

end Talmud.ProtestTransit
