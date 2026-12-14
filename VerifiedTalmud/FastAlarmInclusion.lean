import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 14a:7-10. Rav Yehuda and Rav agree about shofar and dispute whether Aneinu also counts.
MODEL: Represent a proposed alarm by the components it contains, using the clarification rather than the exclusive opening assumption.
-/
namespace Talmud.FastAlarmInclusion
open Catalog

def test (v : Person) (s a : Prop) := v=«rav-yehudah-b-yechezkel» ∧ s ∨ v=«rav» ∧ (s ∨ a)

theorem criterion (s a : Prop) :
    test «rav» s a ∧ ¬test «rav-yehudah-b-yechezkel» s a ↔ ¬s ∧ a := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (s a : Prop) (h : test «rav-yehudah-b-yechezkel» s a) :
    test «rav» s False ∧ test «rav-yehudah-b-yechezkel» s False ∧ (test «rav» False a ↔ a) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.FastAlarmInclusion
