import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 149a:1-6. Rav Beivai cites erasure, Abaye reading business records.
MODEL: Compare the proposed low wall and engraved board examples by their respective risks. These distinctions are challenged later in the discussion.
-/
namespace Talmud.ListConcerns
open Catalog

def test (v : Person) (erasable confusable : Prop) := (v=«rav-bivi» ∧ erasable) ∨ (v=«abaye» ∧ confusable)

theorem contrast (e c : Prop) :
    (test «rav-bivi» e c ↔ test «abaye» e c) ↔ (e ↔ c) := by
  simp [test,«rav-bivi»,«abaye»] at * <;> grind

theorem combined (e c : Prop) :
    ((test «rav-bivi» e c ∨ test «abaye» e c) ∧ ¬test «abaye» e c) ↔ e ∧ ¬c := by
  simp [test,«rav-bivi»,«abaye»] at * <;> grind

end Talmud.ListConcerns
