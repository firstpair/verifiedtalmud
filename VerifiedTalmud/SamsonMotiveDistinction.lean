import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 9b:11-12. The answer distinguishes a divine purpose from Samson’s own reason for acting.
MODEL: Contrast a reading where divine purpose excludes personal motivation with one allowing both. Test the attribution of motive only.
-/
namespace Talmud.SamsonMotiveDistinction
open Catalog

def test (v : Person) (exclusive purpose personal : Prop) := v=«samson» ∧ personal ∧ ¬(exclusive ∧ purpose)

theorem criterion (d p : Prop) :
    test «samson» False d p ∧ ¬test «samson» True d p ↔ d ∧ p := by
  simp [test] at * <;> grind

theorem boundary (e p : Prop) :
    (test «samson» e True p ↔ test «samson» e False p) ↔ (p → ¬e) := by
  simp [test] at * <;> grind

end Talmud.SamsonMotiveDistinction
