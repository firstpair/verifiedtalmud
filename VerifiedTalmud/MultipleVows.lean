import VerifiedTalmud.Catalog

namespace Talmud.MultipleVows
open Catalog
set_option autoImplicit false

def attachments (p : Person) (n a u : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n=100 ∧ a+u=n)

theorem uniqueAuthority (n a u : Nat) (x : attachments «rabbi-yochanan-b-napacha» n a u) (h : a≤1) : 99≤u ∧ (a=0 ↔ u=100) := by
  unfold attachments at *
  grind

theorem symmetry (n a u : Nat) (x : attachments «rabbi-yochanan-b-napacha» n a u) (h : a=0 ∨ u=0) : a≠1 ∧ (a>0 → a=n) := by
  unfold attachments at *
  grind

end Talmud.MultipleVows
