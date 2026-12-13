import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:4:14. Rav Yehuda asks Rabbi Elazar about return after loss and the answer excludes making the owners handle a dead animal.
MODEL: Test tender of a live animal and restoration in the original condition as separate necessary conditions from the two derivations. Limit to the argument over the disputed form of return.
-/
namespace Talmud.RestitutionCondition
open Catalog

def test (v w : Person) (l s : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rabbi-elazar-b-pedat» ∧ (l ∧ s)

theorem criterion (l s : Prop) :
    (l ∧ ¬test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» l s) ↔ l ∧ ¬s := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (l s : Prop) (q : ¬test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» l s) :
    (test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» True s ∨ test «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» l True) ↔ ¬(l ↔ s) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.RestitutionCondition
