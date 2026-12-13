import VerifiedTalmud.Catalog

namespace Talmud.ParentPledges
open Catalog
set_option autoImplicit false

def pledge (p : Person) (a b x : Nat) := p=«rav» ∧ x=a+b

theorem balance (a b x : Nat) (h : pledge «rav» a b x) : a≤x ∧ x-a=b ∧ x-b=a := by
  unfold pledge at *
  grind

theorem reallocate (a b x k : Nat) (h : pledge «rav» a b x) : pledge «rav» (a+k) (b-k) x ↔ k≤b := by
  unfold pledge at *
  grind

end Talmud.ParentPledges
