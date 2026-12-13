import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:1:6. The visibility rule for stones is tested against opposed rulings of Resh Lakish and Rabbi Yohanan about a broken idol.
MODEL: Compare the unqualified broken-idol permissions with the Sages’ permission for a nonvisible stone under a hypothetical common scope. The two ensuing restoration clauses both read permitted and are not emended here.
-/
namespace Talmud.FragmentVisibilityChallenge
open Catalog

def test (v : Person) (s : Prop) := v=«rabbi-shimon-b-lakish» ∧ (True ↔ ¬s) ∨ v=«rabbi-yochanan-b-napacha» ∧ (False ↔ ¬s)

theorem criterion (s : Prop) :
    test «rabbi-shimon-b-lakish» s ↔ ¬test «rabbi-yochanan-b-napacha» s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s q : Prop) :
    (test «rabbi-shimon-b-lakish» s ∧ test «rabbi-yochanan-b-napacha» q) ↔ ¬s ∧ q := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FragmentVisibilityChallenge
