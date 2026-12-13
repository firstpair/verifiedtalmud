import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:5:6. Rabbi Yohanan and Rabbi Elazar differ over whether kindling teaches about the other kinds of work.
MODEL: Test compatibility with the same purpose requirement for other work and kindling. Elazar’s local reading imposes no equality. Leave the later alternatives unattributed.
-/
namespace Talmud.KindlingScopeChallenge
open Catalog

def test (v : Person) (k o : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (k ↔ o) ∨ v=«rabbi-elazar-b-pedat»

theorem criterion (k o : Prop) :
    test «rabbi-elazar-b-pedat» k o ∧ ¬test «rabbi-yochanan-b-napacha» k o ↔ (k ↔ ¬o) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (k o : Prop) (h : test «rabbi-yochanan-b-napacha» k o) :
    test «rabbi-yochanan-b-napacha» (¬k) (¬o) ∧ ¬test «rabbi-yochanan-b-napacha» k (¬o) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.KindlingScopeChallenge
