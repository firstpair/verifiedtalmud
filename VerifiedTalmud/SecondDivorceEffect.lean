import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:1:6. The reading based on Rabbi Akiva is tested against Rabbi Ila’s account tying the child’s status to the outstanding divorce.
MODEL: Compare the attributed restrictive classifications for the first husband in this case before and after the second divorce, without treating them as general lineage rules.
-/
namespace Talmud.SecondDivorceEffect
open Catalog

def test (v : Person) (d g : Prop) := v=«rabbi-akiva» ∧ g ∨ v=«rabbi-ila-jerusalem» ∧ g ∧ ¬d

theorem criterion (d g : Prop) :
    test «rabbi-akiva» d g ∧ ¬test «rabbi-ila-jerusalem» d g ↔ d ∧ g := by
  simp [test,«rabbi-akiva»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (d g : Prop) (h : test «rabbi-ila-jerusalem» d g) :
    test «rabbi-akiva» True g ∧ ¬test «rabbi-ila-jerusalem» True g ∧ ¬d := by
  simp [test,«rabbi-akiva»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.SecondDivorceEffect
