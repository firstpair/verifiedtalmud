import VerifiedTalmud.Catalog

namespace Talmud.PublicAudience
open Catalog
set_option autoImplicit false

def publicity (p : Person) (n : Nat) := p=«rabbah-b-rav-huna» ∧ 3≤n

theorem join (a b : Nat) (h : a<3) (k : b<3) : publicity «rabbah-b-rav-huna» (a+b) ↔ 3-a≤b ∧ 0<a := by
  unfold publicity at *
  grind

theorem pivotal (n : Nat) : publicity «rabbah-b-rav-huna» (n+1) ∧ ¬publicity «rabbah-b-rav-huna» n ↔ n=2 := by
  unfold publicity at *
  grind

end Talmud.PublicAudience
