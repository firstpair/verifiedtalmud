import VerifiedTalmud.Catalog

namespace Talmud.SevenSeas
open Catalog
set_option autoImplicit false

def inventory (p : Person) (n a : Nat) := p=«diocletian» ∧ (n=7 ∧ 0<a)

theorem challenge (n a : Nat) (x : inventory «diocletian» n a) : n+a>7 ∧ (n+a=8 ↔ a=1) := by
  unfold inventory at *
  grind

theorem preserve (n a k : Nat) (x : inventory «diocletian» n a) (h : k≤n) : (n-k+a=7 ↔ k=a) ∧ (n-k+a=7 → 0<k) := by
  unfold inventory at *
  grind

end Talmud.SevenSeas
