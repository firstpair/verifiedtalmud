import VerifiedTalmud.Catalog

namespace Talmud.RetainingRim
open Catalog
set_option autoImplicit false

def affected (p : Person) (r : Prop) (n : Nat) := p=«rabbi-yannai» ∧ (1≤n ∧ n≤10 ∧ (r ∨ n=1))

theorem extension (n : Nat) : (affected «rabbi-yannai» True n ∧ ¬affected «rabbi-yannai» False n) ↔ 2≤n ∧ n≤10 := by
  unfold affected at *
  grind

theorem identify (r : Prop) (a b : Nat) (x : affected «rabbi-yannai» r a) (y : affected «rabbi-yannai» r b) (d : a≠b) : r ∧ affected «rabbi-yannai» r 10 := by
  unfold affected at *
  grind

end Talmud.RetainingRim
