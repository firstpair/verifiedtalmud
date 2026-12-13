import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 15b:6-9. Rav Yehuda’s possible reply distinguishes an accomplished act from prospective permission.
MODEL: Represent the conditional prohibition by excluding eating followed by travel. Test the residual freedom to go when the loaf was not eaten, without deriving prospective permission from verbal tense.
-/
namespace Talmud.ConditionalLoafTenses
open Catalog

def test (v : Person) (e g : Prop) := v=«rav-yehudah-b-yechezkel» ∧ (¬(e ∧ g))

theorem criterion (e : Prop) :
    (test «rav-yehudah-b-yechezkel» e True ↔ test «rav-yehudah-b-yechezkel» e False) ↔ ¬e := by
  simp [test] at * <;> grind

theorem boundary (e g : Prop) :
    ¬test «rav-yehudah-b-yechezkel» e (¬g) ↔ e ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.ConditionalLoafTenses
