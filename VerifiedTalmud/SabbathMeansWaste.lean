import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147b:15. Rabbi Yohanan distinguishes means while the cited baraita invokes waste even on weekdays.
MODEL: Compare only the Sabbath-specific drug restriction with an additional independent waste restriction for unnecessary action.
-/
namespace Talmud.SabbathMeansWaste
open Catalog

def test (v : Person) (s d w r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((r ↔ (s ∧ d ∨ w)))

theorem criterion (s d w : Prop) :
    test «rabbi-yochanan-b-napacha» s d w True ∧ ¬test «rabbi-yochanan-b-napacha» s d False True ↔ w ∧ (¬s ∨ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (s d w r : Prop) (q : test «rabbi-yochanan-b-napacha» s d w r) :
    ¬test «rabbi-yochanan-b-napacha» (¬s) d w r ↔ d ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.SabbathMeansWaste
