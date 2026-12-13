import VerifiedTalmud.Catalog

namespace Talmud.HospitalityPromise
open Catalog
set_option autoImplicit false

def generous (p : Person) (s d : Nat) := p=«rabbi-elazar-b-pedat» ∧ (s<d)

theorem balance (s d a b : Nat) (h : generous «rabbi-elazar-b-pedat» s d) (y : generous «rabbi-elazar-b-pedat» a b) : generous «rabbi-elazar-b-pedat» (s+a) (d+b) ∧ d+b-(s+a)=(d-s)+(b-a) := by
  unfold generous at *
  grind

theorem contrast (s d a b : Nat) (h : generous «rabbi-elazar-b-pedat» s d) (k : b<a) : generous «rabbi-elazar-b-pedat» (s+a) (d+b) ↔ a-b<d-s := by
  unfold generous at *
  grind

end Talmud.HospitalityPromise
