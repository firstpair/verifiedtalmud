import VerifiedTalmud.Catalog

namespace Talmud.SurplusRisk
open Catalog
set_option autoImplicit false

def wage (p : Person) (t g k : Nat) := p=«rav» ∧ k=g-t ∨ p=«shmuel-(amora)» ∧ k=max 1 (g-t)

theorem empty (t g a b : Nat) (x : wage «rav» t g a) (y : wage «shmuel-(amora)» t g b) : (a=0 ↔ g≤t) ∧ (a<b ↔ g≤t) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold wage at *
  grind

theorem rise (t g a b : Nat) (x : wage «rav» t g a) (y : wage «shmuel-(amora)» t g b) : b≤a+1 ∧ (a=b → t+a=g) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold wage at *
  grind

end Talmud.SurplusRisk
