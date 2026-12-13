import VerifiedTalmud.Catalog

namespace Talmud.RooftopBound
open Catalog
set_option autoImplicit false

def roof (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ n≤2 ∨ p=«rav» ∧ n≤60

theorem interval (n : Nat) : (roof «rav» n ∧ ¬ roof «shmuel-(amora)» n) ↔ 2<n ∧ n≤60 := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold roof at *
  grind

theorem join (a b : Nat) (x : roof «shmuel-(amora)» a) (y : roof «shmuel-(amora)» b) : roof «rav» (a+b) ∧ (¬ roof «shmuel-(amora)» (a+b) ↔ 2<a+b) := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold roof at *
  grind

end Talmud.RooftopBound
