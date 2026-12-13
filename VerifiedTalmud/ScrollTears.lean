import VerifiedTalmud.Catalog

namespace Talmud.ScrollTears
open Catalog
set_option autoImplicit false

def tears (p : Person) (a b n : Nat) := p=«rabbi-chanina-b-chama» ∧ (a<n ∧ b<n ∧ a≠b)

theorem minimum (a b n : Nat) (x : tears «rabbi-chanina-b-chama» a b n) : 2≤n ∧ (n=2 → a+b=1) := by
  unfold tears at *
  grind

theorem order (a b n : Nat) (x : tears «rabbi-chanina-b-chama» a b n) : tears «rabbi-chanina-b-chama» b a n ∧ ¬tears «rabbi-chanina-b-chama» a a n ∧ tears «rabbi-chanina-b-chama» (a+1) (b+1) (n+1) := by
  unfold tears at *
  grind

end Talmud.ScrollTears
