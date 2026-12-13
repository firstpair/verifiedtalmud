import VerifiedTalmud.Catalog

namespace Talmud.GuardCategories
open Catalog
set_option autoImplicit false

def classes (p : Person) (u b : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (u=3 ∧ b=u+1)

theorem expansion (u b : Nat) (x : classes «rav-yehudah-b-yechezkel» u b) : b=4 ∧ b-u=1 ∧ u<b := by
  unfold classes at *
  grind

theorem overlap (u b n : Nat) (x : classes «rav-yehudah-b-yechezkel» u b) (a : n≤u) : b-n=(u-n)+1 ∧ u-n<b-n := by
  unfold classes at *
  grind

end Talmud.GuardCategories
