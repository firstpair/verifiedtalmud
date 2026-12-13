import VerifiedTalmud.Catalog

namespace Talmud.SharedCourier
open Catalog
set_option autoImplicit false

def covers (p : Person) (c a : Nat) := p=«rabbah-b-nachmani» ∧ (c=1 ∧ c+a=5)

theorem representation (c a : Nat) (h : covers «rabbah-b-nachmani» c a) : a=4 ∧ a>c := by
  unfold covers at *
  grind

theorem gap (c a : Nat) (h : covers «rabbah-b-nachmani» c a) (b : Nat) (k : b<a) : c+b<5 ∧ ¬covers «rabbah-b-nachmani» c b := by
  unfold covers at *
  grind

end Talmud.SharedCourier
