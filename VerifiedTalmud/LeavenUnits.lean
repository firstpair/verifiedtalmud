import VerifiedTalmud.Catalog

namespace Talmud.LeavenUnits
open Catalog
set_option autoImplicit false

def halfUnit (p : Person) (o h x : Nat) := (p=«abaye» ∧ 2*x=o) ∨ (p=«rava» ∧ 2*x=h)

theorem agree (o h x : Nat) (a : halfUnit «abaye» o h x) : halfUnit «rava» o h x ↔ o=h := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold halfUnit at *
  grind

theorem difference (o h x y : Nat) (a : halfUnit «abaye» o h x) (b : halfUnit «rava» o h y) : 2*(y-x)=h-o ∧ (x<y ↔ o<h) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold halfUnit at *
  grind

end Talmud.LeavenUnits
