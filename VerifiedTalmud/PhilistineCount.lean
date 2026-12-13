import VerifiedTalmud.Catalog

namespace Talmud.PhilistineCount
open Catalog
set_option autoImplicit false

def lords (p : Person) (n x : Nat) := p=«rabbi-yonatan» ∧ n=6 ∧ n=5+x ∨ p=«rav» ∧ n+1=6 ∧ n=5+x

theorem filter (n x : Nat) (h : lords «rabbi-yonatan» n x ∨ lords «rav» n x) : (6-n)+x=1 ∧ (x=1 ↔ n=6) := by
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold lords at *
  grind

theorem agreement (n x m y : Nat) (a : lords «rabbi-yonatan» n x) (b : lords «rav» m y) : n=m+1 ∧ n-x=m-y ∧ x=y+1 := by
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold lords at *
  grind

end Talmud.PhilistineCount
