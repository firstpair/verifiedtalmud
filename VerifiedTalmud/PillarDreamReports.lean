import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:6:12. The students add a second prediction to an earlier interpretation of the same dream image.
MODEL: Compare only the content of the reported interpretations, not the truth or efficacy of predictions. The teacher’s name varies in the Hebrew and is left unresolved.
-/
namespace Talmud.PillarDreamReports
open Catalog

def test (s b d : Prop) := b ∧ (s → d)

theorem criterion (b d : Prop) :
    test False b d ∧ ¬test True b d ↔ b ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (s b d : Prop) (q : ¬test s b d) :
    test s b True ↔ s ∧ b ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.PillarDreamReports
