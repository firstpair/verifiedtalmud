import VerifiedTalmud.Catalog

namespace Talmud.HeapScale
open Catalog
set_option autoImplicit false

def minimum (p : Person) (n d : Nat) := 0<n ∧ d≤n ∧ (p=«rabbi-yonatan» ∧ n≤100*d ∨ p=«rabbi-yannai» ∧ n≤1000*d)

theorem gap (n d : Nat) : (minimum «rabbi-yannai» n d ∧ ¬minimum «rabbi-yonatan» n d) ↔ 100*d<n ∧ n≤1000*d := by
  have distinct : «rabbi-yonatan» ≠ «rabbi-yannai» := by decide
  unfold minimum at *
  grind

theorem single (n : Nat) : (minimum «rabbi-yannai» n 1 ∧ ¬minimum «rabbi-yonatan» n 1) ↔ 101≤n ∧ n≤1000 := by
  have distinct : «rabbi-yonatan» ≠ «rabbi-yannai» := by decide
  unfold minimum at *
  grind

end Talmud.HeapScale
