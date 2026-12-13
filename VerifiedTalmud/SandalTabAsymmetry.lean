import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:2:5. Rabbi Yehuda distinguishes the sandal’s inner break from its outer break.
MODEL: Consider the original impure sandal with two tabs. Distinguish loss of both, the anonymous rule for a surviving tab and Rabbi Yehuda’s refinement disqualifying a lone outer break. Test continued impurity with u selecting the refinement.
-/
namespace Talmud.SandalTabAsymmetry
open Catalog

def test (v : Person) (u i o : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬(i ∧ o) ∧ (u → ¬(o ∧ ¬i)))

theorem criterion (i o : Prop) :
    test «rabbi-yehudah-b-ilai» False i o ∧ ¬test «rabbi-yehudah-b-ilai» True i o ↔ o ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) :
    (test «rabbi-yehudah-b-ilai» True i o ↔ test «rabbi-yehudah-b-ilai» True o i) ↔ (i ↔ o) := by
  simp [test] at * <;> grind

end Talmud.SandalTabAsymmetry
