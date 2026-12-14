import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 74a:10-12. Rabbi Yohanan questions how Rabbi Elazar son of Rabbi Shimon’s destination differs from his father’s.
MODEL: Test the dilemma assuming upper placement duplicates the father and lower placement is possible only as disposal. Require the view to differ and allow the objection to disposal to be switched on.
-/
namespace Talmud.RemainderLocationDilemma
open Catalog

def test (v w : Person) (u d o : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-shimon» ∧ (¬u ∧ (¬u → d) ∧ (o → ¬d))

theorem criterion (u d o : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d o) :
    d ∧ ¬o ∧ ¬u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (u d : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d False ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d True ↔ ¬u ∧ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.RemainderLocationDilemma
