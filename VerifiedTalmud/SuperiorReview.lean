import VerifiedTalmud.Catalog

namespace Talmud.SuperiorReview
open Catalog
set_option autoImplicit false

def superior (p : Person) (w n a b : Nat) := p=«rav-nachman-b-yaakov» ∧ (w<a ∧ n<b)

theorem transitive (w n a b c d : Nat) (x : superior «rav-nachman-b-yaakov» w n a b) (y : superior «rav-nachman-b-yaakov» a b c d) : superior «rav-nachman-b-yaakov» w n c d ∧ ¬superior «rav-nachman-b-yaakov» c d w n := by
  unfold superior at *
  grind

theorem mixed (w n a b : Nat) (x : w<a) (y : b<n) : ¬superior «rav-nachman-b-yaakov» w n a b ∧ ¬superior «rav-nachman-b-yaakov» a b w n := by
  unfold superior at *
  grind

end Talmud.SuperiorReview
