import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 2:1:5. Rabbi Yehuda includes sowing flax at the rain while Rabbi Yose raises another crop or another week.
MODEL: Model permission in the cited window versus a necessity screen suggested by the objections, allowing substitutes independently. No general mourning ruling.
-/
namespace Talmud.FlaxDelayAlternatives
open Catalog

def test (v : Person) (z c d : Prop) := z ∧ (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-yose-b-chalafta» ∧ ¬c ∧ ¬d)

theorem criterion (z c d : Prop) :
    test «rabbi-yehudah-b-ilai» z c d ∧ ¬test «rabbi-yose-b-chalafta» z c d ↔ z ∧ (c ∨ d) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (z c : Prop) :
    test «rabbi-yose-b-chalafta» z c False ∧ ¬test «rabbi-yose-b-chalafta» z c True ↔ z ∧ ¬c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FlaxDelayAlternatives
