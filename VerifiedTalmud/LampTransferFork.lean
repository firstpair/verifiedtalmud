import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 22b:4-5. Rav Huna son of Rav Yehoshua conditions transfer on whether lighting or placement performs the commandment.
MODEL: Encode the two stated conditionals independently and examine consistency, without presuming the dilemma resolved.
-/
namespace Talmud.LampTransferFork
open Catalog

def test (v : Person) (l p b : Prop) := v=«rav-huna-b-r-yehoshua» ∧ ((l → b) ∧ (p → ¬b))

theorem criterion (l p : Prop) :
    test «rav-huna-b-r-yehoshua» l p True ∧ test «rav-huna-b-r-yehoshua» l p False ↔ ¬l ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (l p b : Prop) (q : test «rav-huna-b-r-yehoshua» l p b) (h : l ∨ p) :
    (b ↔ l) ∧ (¬b ↔ p) := by
  simp [test] at * <;> grind

end Talmud.LampTransferFork
