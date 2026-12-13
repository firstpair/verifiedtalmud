import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 39a:7. Rav Yosef corrects the report to Rav that winding a majority remains valid.
MODEL: Measure wound a and loose b portions in common units. Model only express coverage of this majority concession, not exclusion of valid shorter windings.
-/
namespace Talmud.WoundMajorityAllowance
open Catalog

def test (v w : Person) (a b : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«rav» ∧ (b<a)

theorem criterion (a b k : Nat) (h : k≤a) :
    test «rav-yosef-b-chiyya» «rav» (a-k) (b+k) ↔ b+2*k<a := by
  simp [test,«rav-yosef-b-chiyya»,«rav»] at * <;> omega

theorem boundary (a b : Nat) (q : test «rav-yosef-b-chiyya» «rav» a b) :
    test «rav-yosef-b-chiyya» «rav» a (b+(a-b-1)) ∧ ¬test «rav-yosef-b-chiyya» «rav» a (b+(a-b)) := by
  simp [test,«rav-yosef-b-chiyya»,«rav»] at * <;> omega

end Talmud.WoundMajorityAllowance
