import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:8:5. Three alternative attributions describe students inferring possible mistrust from early harvesting until the owner explains spoilage.
MODEL: Keep all three possible groups, using Akiva as in the Hebrew rather than Jacob. Consider timing and mistrust as possible explanations, not a finding of motive.
-/
namespace Talmud.FigHarvestCountermodel
open Catalog

def test (v : Person) (m s : Prop) := (v=«rabbi-chiyya-b-abba» ∨ v=«rabbi-yose-b-chalafta» ∨ v=«rabbi-akiva») ∧ (m ∨ s)

theorem criterion (m s : Prop) (h : test «rabbi-chiyya-b-abba» m s) (q : ¬m) :
    test «rabbi-yose-b-chalafta» False s ∧ test «rabbi-akiva» False s ∧ s := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yose-b-chalafta»,«rabbi-akiva»] at * <;> grind

theorem boundary (s : Prop) :
    (test «rabbi-chiyya-b-abba» True s ∧ test «rabbi-akiva» False s) ↔ s := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yose-b-chalafta»,«rabbi-akiva»] at * <;> grind

end Talmud.FigHarvestCountermodel
