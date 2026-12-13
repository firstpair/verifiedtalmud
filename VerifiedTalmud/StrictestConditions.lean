import VerifiedTalmud.Catalog

namespace Talmud.StrictestConditions
open Catalog
set_option autoImplicit false

def joint (p : Person) (a b t : Nat) := p=«shimon-bar-yochai» ∧ t≤a ∧ t≤b

theorem earliest (a b t : Nat) : joint «shimon-bar-yochai» a b t ↔ t≤min a b := by
  unfold joint at *
  grind

theorem delay (a b t k : Nat) (h : joint «shimon-bar-yochai» a b t) : joint «shimon-bar-yochai» a b (t+k) ↔ k≤min a b-t := by
  unfold joint at *
  grind

end Talmud.StrictestConditions
