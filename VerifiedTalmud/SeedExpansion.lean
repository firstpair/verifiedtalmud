import VerifiedTalmud.Catalog

namespace Talmud.SeedExpansion
open Catalog
set_option autoImplicit false

def endpoints (p : Person) (a f i : Nat) := p=«rava» ∧ (f≤a ∧ f≤i)

theorem lapse (a f i m : Nat) (h : endpoints «rava» a f i) : ¬ endpoints «rava» a f m ↔ m<f := by
  unfold endpoints at *
  grind

theorem recovery (a f i m d : Nat) (h : endpoints «rava» a f i) (x : m<f) : endpoints «rava» a f (m+d) ↔ f-m≤d := by
  unfold endpoints at *
  grind

end Talmud.SeedExpansion
