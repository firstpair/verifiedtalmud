import VerifiedTalmud.Catalog

namespace Talmud.DefectiveRelease
open Catalog
set_option autoImplicit false

def test (p : Person) (b : Prop) (n a : Nat) := p=«rabbah-b-rav-huna» ∧ (b → n≤a)

theorem objection (b : Prop) (n a : Nat) (h : test «rabbah-b-rav-huna» b n a) (x : a<n) : ¬b := by
  unfold test at *
  grind

theorem distinguish (n : Nat) : (test «rabbah-b-rav-huna» False n 1 ∧ ¬test «rabbah-b-rav-huna» True n 1) ↔ 2≤n := by
  unfold test at *
  grind

end Talmud.DefectiveRelease
