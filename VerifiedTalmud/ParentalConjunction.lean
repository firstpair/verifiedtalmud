import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 66a:9-10. Rabbi Yoshiya uses the repeated text to reach individual parents. Rabbi Yonatan needs an explicit together to require both.
MODEL: Compare their grammatical starting points before additional textual evidence.
-/
namespace Talmud.ParentalConjunction
open Catalog

def test (v : Person) (father mother : Prop) := (father ∧ mother) ∨ (v=«rabbi-yonatan» ∧ (father ∨ mother))

theorem gap (f m : Prop) :
    (test «rabbi-yonatan» f m ∧ ¬test «rabbi-yoshiah» f m) ↔ ¬(f ↔ m) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem supplement (f m : Prop) :
    (test «rabbi-yoshiah» f m ∨ (f ∧ ¬m) ∨ (m ∧ ¬f)) ↔ test «rabbi-yonatan» f m := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.ParentalConjunction
