import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 94b:23-25. Rabbi Yonatan reads paired terms distributively. Rabbi Yoshiya requires added language to include either separately.
MODEL: Compare the initial readings before explicit separation, leaving the final laws intact.
-/
namespace Talmud.SeparateEvents
open Catalog

def test (v : Person) (first second : Prop) := (first ∧ second) ∨ v=«rabbi-yonatan» ∧ (first ∨ second)

theorem difference (a b : Prop) :
    (test «rabbi-yonatan» a b ∧ ¬test «rabbi-yoshiah» a b) ↔ ¬(a ↔ b) := by
  simp [test,«rabbi-yonatan»,«rabbi-yoshiah»] at * <;> grind

theorem completion (a b : Prop) :
    test «rabbi-yonatan» a b ↔ test «rabbi-yoshiah» a b ∨ (a ∧ ¬b) ∨ (¬a ∧ b) := by
  simp [test,«rabbi-yonatan»,«rabbi-yoshiah»] at * <;> grind

end Talmud.SeparateEvents
