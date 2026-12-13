import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:7:6. Rabbi Meir and Rabbi Yose differ about the reach of disqualification for false testimony.
MODEL: Compare monetary and criminal domains only, indexing both prior and proposed testimony by whether criminal. Use the cited comparison, not a final determination for new moon witnesses.
-/
namespace Talmud.WitnessDisqualificationReach
open Catalog

def test (v : Person) (c p : Prop) := v=«rabbi-meir» ∨ v=«rabbi-yose-b-chalafta» ∧ (c ∨ ¬p)

theorem criterion (c p : Prop) :
    test «rabbi-meir» c p ∧ ¬test «rabbi-yose-b-chalafta» c p ↔ ¬c ∧ p := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (c p q : Prop) (h : test «rabbi-yose-b-chalafta» c p) (k : test «rabbi-yose-b-chalafta» p q) :
    test «rabbi-yose-b-chalafta» c q ∧ (test «rabbi-meir» c q ↔ test «rabbi-yose-b-chalafta» c q) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.WitnessDisqualificationReach
