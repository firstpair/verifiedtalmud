import VerifiedTalmud.Catalog

namespace Talmud.SarahComparison
open Catalog
set_option autoImplicit false

def strictHalf (p : Person) (a s : Nat) := p=«rabbi-hanina-b-pappa» ∧ (2*a<s)

theorem gap (a s : Nat) (h : strictHalf «rabbi-hanina-b-pappa» a s) : a<s-a ∧ a<s := by
  unfold strictHalf at *
  grind

theorem edge (a k : Nat) : (¬strictHalf «rabbi-hanina-b-pappa» a (2*k) ∧ strictHalf «rabbi-hanina-b-pappa» a (2*k+1)) ↔ a=k := by
  unfold strictHalf at *
  grind

end Talmud.SarahComparison
