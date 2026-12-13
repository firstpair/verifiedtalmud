import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98b:2-4. Rav Huna son of Rav Yehoshua questions the scope of Rabbi Shimon’s monetary-cause rule.
MODEL: Compare a general reading g with one limited to intrinsically monetary property i. Assume consequential loss and use d for a separate duty of elimination blocking this basis of liability.
-/
namespace Talmud.IntrinsicValueObjection
open Catalog

def test (v w : Person) (g i d : Prop) := v=«rav-huna-b-r-yehoshua» ∧ w=«shimon-bar-yochai» ∧ (¬d ∧ (g ∨ i))

theorem criterion (i d : Prop) :
    test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» True i d ∧ ¬test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» False i d ↔ ¬i ∧ ¬d := by
  simp [test,«rav-huna-b-r-yehoshua»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (g i : Prop) :
    test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» g i False ∧ ¬test «rav-huna-b-r-yehoshua» «shimon-bar-yochai» g i True ↔ g ∨ i := by
  simp [test,«rav-huna-b-r-yehoshua»,«shimon-bar-yochai»] at * <;> grind

end Talmud.IntrinsicValueObjection
