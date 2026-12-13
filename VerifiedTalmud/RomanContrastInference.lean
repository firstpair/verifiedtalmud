import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 24a:33. Rabbi Akiva and Rabbi Yehoshua’s group respond differently to the same sound of Rome.
MODEL: Represent a proposed common rule that shared evidence about security and devastation determines equal responses. Test its consistency with the described laughter and tears without supplying the reply on the next page.
-/
namespace Talmud.RomanContrastInference
open Catalog

def test (v w : Person) (s d x y : Prop) := v=«rabbi-akiva» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (s ∧ d → (x ↔ y))

theorem criterion (s d : Prop) :
    ¬test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» s d True False ↔ s ∧ d := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (d x y : Prop) (h : test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» True d x y) (q : ¬(x ↔ y)) :
    ¬d ∧ test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» False d y x := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.RomanContrastInference
