import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 32b:9. The baraita connects mill sounds in Burni with a circumcision and lamplight in Beror Hayil with a feast.
MODEL: Treat the two announcements as sufficient evidence in their respective settings. Do not infer that a missing announcement excludes an event.
-/
namespace Talmud.LocalCelebrationEvidence
open Catalog

def test (m l c f : Prop) := (m → c) ∧ (l → f)

theorem criterion (m l c f : Prop) (h : test m l c f) (q : ¬(c ∧ f)) :
    ¬(m ∧ l) ∧ (m → ¬f) := by
  simp [test] at * <;> grind

theorem boundary (m l c f : Prop) (h : test m l c f) :
    test m l (¬c) (¬f) ↔ ¬m ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.LocalCelebrationEvidence
