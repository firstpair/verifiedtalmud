import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 17b:11-12. Rav Yosef defends coarse dating by comparison with unknown hours within a known day.
MODEL: Model a recorded period as a nonempty half-open interval. Distinguish events definitely before every possible date from those after it.
-/
namespace Talmud.PartialDate
open Catalog

def test (v : Person) (start size event : Nat) := v=«rav-yosef-b-chiyya» ∧ (event<start ∨ start+size≤event)

theorem ambiguous (a n e : Nat) :
    ¬test «rav-yosef-b-chiyya» a n e ↔ a≤e ∧ e<a+n := by
  simp [test] at * <;> omega

theorem refinement (a n b m e : Nat) (p : a≤b) (q : b+m≤a+n) (h : test «rav-yosef-b-chiyya» a n e) :
    test «rav-yosef-b-chiyya» b m e ∧ (e<a ↔ e<b) := by
  simp [test] at * <;> omega

end Talmud.PartialDate
