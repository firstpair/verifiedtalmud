import VerifiedTalmud.Catalog

namespace Talmud.SowingMinimum
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n : Nat) := p=«rabbi-yoshiah» ∧ 2≤n ∨ p=«rabbi-yonatan» ∧ 1≤n

theorem single (n : Nat) : (threshold «rabbi-yonatan» n ∧ ¬threshold «rabbi-yoshiah» n) ↔ n=1 := by
  have distinct : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold threshold at *
  grind

theorem addition (n : Nat) : (threshold «rabbi-yoshiah» (n+1) ↔ threshold «rabbi-yonatan» n) ∧ (threshold «rabbi-yoshiah» n → threshold «rabbi-yonatan» n) := by
  have distinct : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold threshold at *
  grind

end Talmud.SowingMinimum
