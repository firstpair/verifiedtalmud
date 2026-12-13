import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:2:3. Rabbi Elazar reports Rabbi Yishmael’s exceptions for ḥalla and orlah to the rule of seven years plus seven.
MODEL: Use completed years from arrival. Test time alone for a planting eligible without conquest.
-/
namespace Talmud.OrlahArrivalException
open Catalog

def test (v : Person) (reporter : Person) (year : Nat) (exception : Prop) := v=«rabbi-yishmael-b-elisha» ∧ reporter=«rabbi-elazar-b-pedat» ∧ (exception ∨ 7+7≤year)

theorem criterion (y : Nat) :
    test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-pedat» y True ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-pedat» y False ↔ y<14 := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (y k : Nat) (_h : ¬test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-pedat» y False) :
    test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-pedat» (y+k) False ↔ 14-y≤k := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.OrlahArrivalException
