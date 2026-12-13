import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 11a:18. Rav Yehuda in Rav’s name explains why the awake party too is exempt in the paired case.
MODEL: Abstract the ordinary actor-specific wakefulness test versus a linked requirement of both being awake. This necessary condition alone does not settle liability.
-/
namespace Talmud.PairedWakefulness
open Catalog

def test (v w : Person) (s a b : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (a ∧ (s → b))

theorem criterion (a b : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» False a b ∧ ¬test «rav-yehudah-b-yechezkel» «rav» True a b ↔ a ∧ ¬b := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rav-yehudah-b-yechezkel» «rav» True a b ↔ test «rav-yehudah-b-yechezkel» «rav» True b a) ∧ ((test «rav-yehudah-b-yechezkel» «rav» False a b ↔ test «rav-yehudah-b-yechezkel» «rav» False b a) ↔ (a ↔ b)) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.PairedWakefulness
