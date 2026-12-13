import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 3:2:5. The discussion uses Yoḥanan’s synagogue Hallel ruling to permit together what would otherwise require interruption.
MODEL: Model discharge of Hallel separately from spacing, comparing a prior recitation with an intervening one. No claim about quantities.
-/
namespace Talmud.SynagogueHallelSpacing
open Catalog

def test (v : Person) (synagogue during together : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (synagogue ∨ during ∧ ¬together)

theorem criterion (s d : Prop) :
    test «rabbi-yochanan-b-napacha» s d False ∧ ¬test «rabbi-yochanan-b-napacha» s d True ↔ ¬s ∧ d := by
  simp [test] at * <;> grind

theorem boundary (d t : Prop) :
    test «rabbi-yochanan-b-napacha» True d t ∧ ¬test «rabbi-yochanan-b-napacha» False d t ↔ ¬d ∨ t := by
  simp [test] at * <;> grind

end Talmud.SynagogueHallelSpacing
