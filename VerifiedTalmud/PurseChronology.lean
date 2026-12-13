import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 86a:6-8. Rav Adda bar Mattana’s objection contrasts the earlier theft obligation with coincident obligations in the dragging case.
MODEL: Test only the priority premise of his examples, leaving which objects are ordinarily drawn to Abaye’s answer.
-/
namespace Talmud.PurseChronology
open Catalog

def test (v : Person) (theft crossing : Nat) := v=«rav-adda-b-matna» ∧ theft<crossing

theorem coincide (t c : Nat) (h : t≤c) :
    ¬test «rav-adda-b-matna» t c ↔ t=c := by
  simp [test] at * <;> omega

theorem movement (t c n : Nat) (h : test «rav-adda-b-matna» t c) :
    test «rav-adda-b-matna» (t+n) c ↔ n<c-t := by
  simp [test] at * <;> omega

end Talmud.PurseChronology
