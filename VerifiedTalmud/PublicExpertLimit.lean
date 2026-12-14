import VerifiedTalmud.Catalog

namespace Talmud.PublicExpertLimit
open Catalog
set_option autoImplicit false

def challenge (p : Person) (n f : Nat) := p=«rabbi-meir» ∧ (n<f)

theorem bound (n f k : Nat) (x : challenge «rabbi-meir» n f) (y : n+k≥f) : k≥f-n ∧ 0<k := by
  unfold challenge at *
  grind

theorem last (n f : Nat) (x : challenge «rabbi-meir» n f) : challenge «rabbi-meir» n f ∧ ¬challenge «rabbi-meir» (n+1) f ↔ n+1=f := by
  unfold challenge at *
  grind

end Talmud.PublicExpertLimit
