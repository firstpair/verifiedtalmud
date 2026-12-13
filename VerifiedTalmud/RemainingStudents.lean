import VerifiedTalmud.Catalog

namespace Talmud.RemainingStudents
open Catalog
set_option autoImplicit false

def remained (p : Person) (n : Nat) := p=«rav» ∧ n=1200 ∨ p=«rav-huna» ∧ n=800

theorem compare (a b : Nat) (h : remained «rav» a) (k : remained «rav-huna» b) : 2*a=3*b ∧ a-b=400 := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold remained at *
  grind

theorem unknown (a b x y : Nat) (h : remained «rav» a) (k : remained «rav-huna» b) : (a+x<b+y ↔ 400+x<y) ∧ (a+x=b+y ↔ y=x+400) := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold remained at *
  grind

end Talmud.RemainingStudents
