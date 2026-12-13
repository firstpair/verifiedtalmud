import VerifiedTalmud.Catalog

namespace Talmud.RefusalScope
open Catalog
set_option autoImplicit false

def remaining (p : Person) (n r : Nat) := p=«rav» ∧ r=0 ∨ p=«rabbi-yochanan-b-napacha» ∧ r=n

theorem disagreement (n a b : Nat) (x : remaining «rav» n a) (y : remaining «rabbi-yochanan-b-napacha» n b) : b-a=n ∧ (a=b ↔ n=0) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remaining at *
  grind

theorem intermediate (n r : Nat) (x : 0<r) (h : r<n) : ¬remaining «rav» n r ∧ ¬remaining «rabbi-yochanan-b-napacha» n r := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remaining at *
  grind

end Talmud.RefusalScope
