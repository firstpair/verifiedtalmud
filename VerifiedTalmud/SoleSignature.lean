import VerifiedTalmud.Catalog

namespace Talmud.SoleSignature
open Catalog
set_option autoImplicit false

def panel (p : Person) (a b s : Nat) := p=«rabbi-yehudah-b-pazi» ∧ (0<a ∧ 0<b ∧ s=1)

theorem counsel (a b s : Nat) (h : panel «rabbi-yehudah-b-pazi» a b s) : s<a+b ∧ 2≤a+b := by
  unfold panel at *
  grind

theorem minimum (a b s : Nat) (h : panel «rabbi-yehudah-b-pazi» a b s) (k : a+b=2) : a=b ∧ a=s ∧ b=s := by
  unfold panel at *
  grind

end Talmud.SoleSignature
