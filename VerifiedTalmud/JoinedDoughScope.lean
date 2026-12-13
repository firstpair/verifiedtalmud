import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:9. Rabbi Zeira asks whether the dispute about adhesion applies only when spontaneous.
MODEL: Compare the proposed narrow and broad scopes, leaving the question open.
-/
namespace Talmud.JoinedDoughScope
open Catalog

def test (v : Person) (h m : Prop) := v=«rav-zera» ∧ (¬h ∨ m)

theorem criterion (h m : Prop) :
    test «rav-zera» h m ∧ ¬test «rav-zera» h False ↔ h ∧ m := by
  simp [test] at * <;> grind

theorem boundary (h m : Prop) :
    (test «rav-zera» h m ↔ test «rav-zera» h (¬m)) ↔ ¬h := by
  simp [test] at * <;> grind

end Talmud.JoinedDoughScope
