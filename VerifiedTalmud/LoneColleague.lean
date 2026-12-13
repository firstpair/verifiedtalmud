import VerifiedTalmud.Catalog

namespace Talmud.LoneColleague
open Catalog
set_option autoImplicit false

def follow (p : Person) (n : Nat) := p=«rav» ∧ n=1 ∨ p=«rav-nachman-b-yaakov» ∧ 0<n

theorem dispute (n : Nat) : follow «rav-nachman-b-yaakov» n ∧ ¬follow «rav» n ↔ 2≤n := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold follow at *
  grind

theorem increase (n k : Nat) (a : follow «rav» n) : (follow «rav-nachman-b-yaakov» (n+k) ∧ ¬follow «rav» (n+k)) ↔ 0<k := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold follow at *
  grind

end Talmud.LoneColleague
