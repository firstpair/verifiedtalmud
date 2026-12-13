import VerifiedTalmud.Catalog

namespace Talmud.SaleClaim
open Catalog
set_option autoImplicit false

def division (p : Person) (s c t : Nat) := p=«shimon-bar-yochai» ∧ (s+c=t)

theorem residue (s c t : Nat) (h : division «shimon-bar-yochai» s c t) : c=t-s ∧ s≤t := by
  unfold division at *
  grind

theorem overreach (s c t u : Nat) (h : division «shimon-bar-yochai» s c t) (x : s<u) : u+c>t ∧ ¬division «shimon-bar-yochai» u c t := by
  unfold division at *
  grind

end Talmud.SaleClaim
