import VerifiedTalmud.Catalog

namespace Talmud.BoundedFieldExtent
open Catalog
set_option autoImplicit false

def scope (p : Person) (t h n : Nat) := p=«rav» ∧ n=t ∨ p=«shmuel-(amora)» ∧ n=h

theorem balance (t h a b : Nat) (x : scope «rav» t h a) (y : scope «shmuel-(amora)» t h b) (z : h≤t) : b≤a ∧ a-b=t-h := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold scope at *
  grind

theorem shared (t h n : Nat) : (scope «rav» t h n ∧ scope «shmuel-(amora)» t h n) ↔ (h=t ∧ n=h) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold scope at *
  grind

end Talmud.BoundedFieldExtent
