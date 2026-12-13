import VerifiedTalmud.Catalog

namespace Talmud.RebukeLimits
open Catalog
set_option autoImplicit false

def stop (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ 2≤n ∨ p=«rabbi-yochanan-b-napacha» ∧ 1≤n

theorem earlier (n : Nat) : (stop «rabbi-yochanan-b-napacha» n ∧ ¬stop «shmuel-(amora)» n) ↔ n=1 := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold stop at *
  grind

theorem progress (n : Nat) : (stop «shmuel-(amora)» (n+1) ↔ stop «rabbi-yochanan-b-napacha» n) ∧ (stop «shmuel-(amora)» n → stop «rabbi-yochanan-b-napacha» n) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold stop at *
  grind

end Talmud.RebukeLimits
