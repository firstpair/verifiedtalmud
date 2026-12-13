import VerifiedTalmud.Catalog

namespace Talmud.AfternoonWood
open Catalog
set_option autoImplicit false

def shares (p : Person) (a b : Nat) := p=«shimon-bar-yochai» ∧ a+b=2 ∧ 0<a ∧ 0<b

theorem unique (a b : Nat) (x : shares «shimon-bar-yochai» a b) : a=1 ∧ b=1 := by
  unfold shares at *
  grind

theorem transfer (a b k : Nat) (x : shares «shimon-bar-yochai» a b) : shares «shimon-bar-yochai» (a+k) (b-k) ↔ k=0 := by
  unfold shares at *
  grind

end Talmud.AfternoonWood
