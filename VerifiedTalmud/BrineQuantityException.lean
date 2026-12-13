import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:1. Rabbi Yose challenges the quantity distinction and recognizes oil initially put into either ingredient.
MODEL: Contrast the small-quantity test for ordinary brine with initial oil in the water or salt. Test grounds for permission only.
-/
namespace Talmud.BrineQuantityException
open Catalog

def test (v : Person) (a h : Prop) := v=«rabbi-yose-b-chalafta» ∧ (a ∨ h)

theorem criterion (s a h : Prop) :
    (s ↔ test «rabbi-yose-b-chalafta» a h) ↔ (s ∧ (a ∨ h)) ∨ (¬s ∧ ¬a ∧ ¬h) := by
  simp [test] at * <;> grind

theorem boundary (a h : Prop) :
    test «rabbi-yose-b-chalafta» a h ∧ ¬test «rabbi-yose-b-chalafta» False h ↔ a ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.BrineQuantityException
