import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:5-8. Rabbi Elazar’s reading of Moses’ prayer is followed by the school of Rabbi Yannai’s separate gold argument.
MODEL: Compare textual support for the same characterization. The first path requires the alternative reading and its force as rebuke. The second relies on the interpretation of abundance as cause. These are independent readings, not proof of historical causation.
-/
namespace Talmud.MosesTwoAppeals
open Catalog

def test (v w : Person) (a r c : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«moses» ∧ (a ∧ r ∨ c)

theorem criterion (a r c : Prop) :
    test «rabbi-elazar-b-pedat» «moses» a r c ∧ ¬test «rabbi-elazar-b-pedat» «moses» False r c ↔ a ∧ r ∧ ¬c := by
  simp [test,«rabbi-elazar-b-pedat»,«moses»] at * <;> grind

theorem boundary (a r c : Prop) :
    test «rabbi-elazar-b-pedat» «moses» False r c ∧ test «rabbi-elazar-b-pedat» «moses» a r False ↔ a ∧ r ∧ c := by
  simp [test,«rabbi-elazar-b-pedat»,«moses»] at * <;> grind

end Talmud.MosesTwoAppeals
