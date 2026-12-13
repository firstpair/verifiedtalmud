import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 53a:12-17. Ḥizkiyya and Rabbi Yoḥanan derive the same practical distinction by opposite adjustments to the underlying rule.
MODEL: Restrict to the specified invisible damage. Compare liability with and without the rabbinic intervention.
-/
namespace Talmud.InvisibleLoss
open Catalog

def test (v : Person) (adjusted intentional : Prop) := (adjusted ∧ intentional) ∨ (¬adjusted ∧ v=«hizkiyah-b-hiyya»)

theorem diagnose (a i : Prop) :
    (test «hizkiyah-b-hiyya» a i ↔ test «rabbi-yochanan-b-napacha» a i) ↔ a := by
  simp [test,«hizkiyah-b-hiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem correction (i : Prop) :
    (¬(test «hizkiyah-b-hiyya» False i ↔ test «hizkiyah-b-hiyya» True i) ↔ ¬i) ∧ (¬(test «rabbi-yochanan-b-napacha» False i ↔ test «rabbi-yochanan-b-napacha» True i) ↔ i) := by
  simp [test,«hizkiyah-b-hiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.InvisibleLoss
