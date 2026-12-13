import VerifiedTalmud.Catalog

namespace Talmud.PreservedEligibility
open Catalog
set_option autoImplicit false

def remaining (p : Person) (n : Nat) (f : Prop) (r : Nat) := p=«rav-yosef-b-chiyya» ∧ ((f ∧ n=r+1) ∨ (¬f ∧ n=r))

theorem loss (n r s : Nat) (x : remaining «rav-yosef-b-chiyya» n True r) (y : remaining «rav-yosef-b-chiyya» n False s) : s=r+1 ∧ r<n := by
  unfold remaining at *
  grind

theorem last (n r : Nat) (f : Prop) (h : remaining «rav-yosef-b-chiyya» n f r) (x : 0<n) : r=0 ↔ f ∧ n=1 := by
  unfold remaining at *
  grind

end Talmud.PreservedEligibility
