import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 1:5:4. Rabbi Yohanan reports Rabbi Elazar son of Rabbi Shimon on an unwilling resident, qualified in discussion by refusal.
MODEL: Compare an unrestricted reading to the qualification, with explicit refusal stronger than mere reluctance. Test involuntary participation only, not the beam case.
-/
namespace Talmud.AlleyReluctanceDistinction
open Catalog

def test (v w : Person) (b u r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-shimon» ∧ (u ∧ (b → ¬r))

theorem criterion (u r : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» False u r ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» True u r ↔ u ∧ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (u r : Prop) (h : r → u) :
    (test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» False u r ↔ test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» True u r) ↔ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.AlleyReluctanceDistinction
