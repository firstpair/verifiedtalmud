import VerifiedTalmud.Catalog

namespace Talmud.CityAllowance
open Catalog
set_option autoImplicit false

def within (p : Person) (d c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ d≤2000 ∨ p=«rabbi-elazar-b-pedat» ∧ d+c≤2000

theorem gap (d c : Nat) : (within «rabbi-yochanan-b-napacha» d c ∧ ¬within «rabbi-elazar-b-pedat» d c) ↔ d≤2000 ∧ 2000-d<c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold within at *
  grind

theorem tolerance (d c k : Nat) (x : within «rabbi-elazar-b-pedat» d c) : (within «rabbi-elazar-b-pedat» d (c+k) ↔ k≤2000-d-c) ∧ within «rabbi-yochanan-b-napacha» d (c+k) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold within at *
  grind

end Talmud.CityAllowance
