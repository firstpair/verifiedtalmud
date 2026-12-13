import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 6:8:12. Rabbi Ḥanania of Ono permits Galilee if Judea is unavailable. The passage distinguishes advance permission from later validity.
MODEL: Model Galilee as available and compare the foreign fallback conditional on inability throughout the Land.
-/
namespace Talmud.GalileeFallback
open Catalog

def test (v : Person) (j o r : Prop) := v=«rabbi-hanina-a-man-of-ono» ∧ ((¬o ∧ (r ∨ ¬j)))

theorem criterion (j : Prop) :
    test «rabbi-hanina-a-man-of-ono» j False True ∧ ¬test «rabbi-hanina-a-man-of-ono» j False False ↔ j := by
  simp [test] at * <;> grind

theorem boundary (j r : Prop) :
    test «rabbi-hanina-a-man-of-ono» j False r ∧ ¬test «rabbi-hanina-a-man-of-ono» j True r ↔ r ∨ ¬j := by
  simp [test] at * <;> grind

end Talmud.GalileeFallback
