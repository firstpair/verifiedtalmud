import VerifiedTalmud.Catalog

namespace Talmud.BrokenLoaf
open Catalog
set_option autoImplicit false

def baked (p : Person) (strands : Nat) := (p=«shmuel-(amora)» ∨ p=«rava») ∧ strands=0

theorem both (a b : Nat) : baked «shmuel-(amora)» (a+b) ↔ baked «rava» a ∧ baked «rava» b := by
  have distinct : «shmuel-(amora)» ≠ «rava» := by decide
  unfold baked at *
  grind

theorem infer (a b : Nat) (h : ¬baked «rava» (a+b)) (k : baked «shmuel-(amora)» a) : ¬baked «rava» b ∧ 0<b := by
  have distinct : «shmuel-(amora)» ≠ «rava» := by decide
  unfold baked at *
  grind

end Talmud.BrokenLoaf
