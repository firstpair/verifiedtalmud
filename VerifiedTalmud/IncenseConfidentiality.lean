import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:1:21. Simeon ben Lagos reports refusal to identify the herb and Rabbi Yohanan ben Nuri reports transfer of the scroll.
MODEL: Compare what was shared in the two encounters, with separate flags for showing the herb and entrusting a scroll. A transfer is not assumed to entail disclosure of the plant.
-/
namespace Talmud.IncenseConfidentiality
open Catalog

def test (v : Person) (h s : Prop) := v=«simeon-b-lagos» ∧ ¬h ∨ v=«rabbi-yohanan-b-nuri» ∧ s

theorem criterion (h s : Prop) (a : test «simeon-b-lagos» h s) (b : test «rabbi-yohanan-b-nuri» h s) :
    ¬(s → h) ∧ ¬(¬h → ¬s) := by
  simp [test,«simeon-b-lagos»,«rabbi-yohanan-b-nuri»] at * <;> grind

theorem boundary (h s : Prop) :
    (test «simeon-b-lagos» h s ↔ ¬test «rabbi-yohanan-b-nuri» h s) ↔ (s ↔ h) := by
  simp [test,«simeon-b-lagos»,«rabbi-yohanan-b-nuri»] at * <;> grind

end Talmud.IncenseConfidentiality
