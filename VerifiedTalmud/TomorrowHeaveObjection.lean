import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 18:1:6. Rabbi Eleazar permits the Friday declaration for tomorrow while Rabbi Yose son of Rabbi Abun initially objects and then retracts.
MODEL: Compare their initial readings only. An instruction to declare implies prospective permission p, which implies validity d after declaration. Let i distinguish an instruction from a retrospective case.
-/
namespace Talmud.TomorrowHeaveObjection
open Catalog

def test (v : Person) (i p d : Prop) := (i → p) ∧ (p → d) ∧ (v=«rabbi-elazar-b-pedat» ∧ p ∨ v=«rebbi-yose-b-rebbu-abun» ∧ ¬p)

theorem criterion (i p d : Prop) :
    test «rebbi-yose-b-rebbu-abun» i p d ↔ ¬i ∧ ¬p := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (p d : Prop) (x : Person) (q : test x True p d) :
    x=«rabbi-elazar-b-pedat» ∧ p ∧ d := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.TomorrowHeaveObjection
