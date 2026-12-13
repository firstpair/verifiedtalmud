import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:9:4. Rabbi Jonah transmits the question whether the symbolic fence rule was stated for the top or the side.
MODEL: Model just the opening alternatives. Let t select the top interpretation which also admits the side. Side alone excludes the top. Variable h marks the assessment that Haggai’s remark has force. The forked-pole explanation is separate.
-/
namespace Talmud.FencePlacementFork
open Catalog

def test (v : Person) (t a b h : Prop) := v=«rabbi-yonah» ∧ ((t → a ∧ b ∧ h) ∧ (¬t → b ∧ ¬a ∧ ¬h))

theorem criterion (t a b h : Prop) (q : test «rabbi-yonah» t a b h) :
    b ∧ (a ↔ h) := by
  simp [test] at * <;> grind

theorem boundary (b h : Prop) :
    test «rabbi-yonah» True True b h ∧ test «rabbi-yonah» False False b (¬h) ↔ b ∧ h := by
  simp [test] at * <;> grind

end Talmud.FencePlacementFork
