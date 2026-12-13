import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 14b:5-7. Abaye’s objection and Rav Pappa’s western reading count different phrases as the start of the passage.
MODEL: Use ordered milestones 1 for speaking to Israel, 2 for saying to them and 3 for making fringes. Test whether the rule requiring completion has been triggered, rather than whether one should begin.
-/
namespace Talmud.FringeCompletionTrigger
open Catalog

def test (v : Person) (n : Nat) := v=«abaye» ∧ 2≤n ∨ v=«rav-pappa» ∧ 3≤n

theorem criterion (n : Nat) :
    test «abaye» n ∧ ¬test «rav-pappa» n ↔ n=2 := by
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

theorem boundary (n k : Nat) (h : test «abaye» n) :
    ¬test «rav-pappa» (n+k) ↔ n=2 ∧ k=0 := by
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

end Talmud.FringeCompletionTrigger
