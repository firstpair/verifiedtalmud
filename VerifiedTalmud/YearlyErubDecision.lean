import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 37b:11. Rav Yosef cites Rabbi Shimon’s acceptance of an after-dark choice against the Sages.
MODEL: Assume a standing designation and affirmative choice, excluding the boundary instant. Compare the timely-choice rule.
-/
namespace Talmud.YearlyErubDecision
open Catalog

def test (v w : Person) (p : Prop) (t d : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«shimon-bar-yochai» ∧ (p ∧ t≠d)

theorem criterion (p : Prop) (t d : Nat) :
    test «rav-yosef-b-chiyya» «shimon-bar-yochai» p t d ∧ ¬(p ∧ t<d) ↔ p ∧ d<t := by
  simp [test,«rav-yosef-b-chiyya»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p : Prop) (t d : Nat) (q : test «rav-yosef-b-chiyya» «shimon-bar-yochai» p t d) (h : ¬(p ∧ t<d)) :
    test «rav-yosef-b-chiyya» «shimon-bar-yochai» p t (t+1) ∧ d<t+1 := by
  simp [test,«rav-yosef-b-chiyya»,«shimon-bar-yochai»] at * <;> grind

end Talmud.YearlyErubDecision
