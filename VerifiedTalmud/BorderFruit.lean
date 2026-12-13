import VerifiedTalmud.Catalog

namespace Talmud.BorderFruit
open Catalog
set_option autoImplicit false

def share (p : Person) (l r a : Nat) := p=«rav» ∧ a=l ∨ p=«shmuel-(amora)» ∧ 2*a=l+r

theorem equal (l r a b : Nat) (x : share «rav» l r a) (y : share «shmuel-(amora)» l r b) : (a=b ↔ l=r) ∧ (b<a ↔ r<l) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold share at *
  grind

theorem exception (l r a b : Nat) (x : share «rav» l r a) (y : share «shmuel-(amora)» l r b) (h : r<l) : 2*(a-b)=l-r ∧ 0<a-b := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold share at *
  grind

end Talmud.BorderFruit
