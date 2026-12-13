import VerifiedTalmud.Catalog

namespace Talmud.OrchardReports
open Catalog
set_option autoImplicit false

def inner (report : Person) (d : Nat) :=
  (report = «rav-yosef-b-chiyya» ∧ 4 < d ∧ d < 8) ∨ (report = «rava» ∧ 8 < d ∧ d < 16)

theorem scale (d : Nat) : inner «rav-yosef-b-chiyya» d ↔ inner «rava» (2*d) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rava» := by decide
  unfold inner at *
  grind

theorem noOverlap (x y : Nat) (a : inner «rav-yosef-b-chiyya» x) (b : inner «rava» y) :
    x < 8 ∧ 8 < y ∧ 2 ≤ y-x := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rava» := by decide
  unfold inner at *
  grind

end Talmud.OrchardReports
