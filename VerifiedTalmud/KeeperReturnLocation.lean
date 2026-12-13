import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:1:11. Rabbi Yose bar Hanina’s question distinguishes intent to take from actual taking and the effect of returning elsewhere.
MODEL: Model the closing alternatives for returned property. The actual-taking branch requires diminution, and a return to the original place defeats the stated continuing liability.
-/
namespace Talmud.KeeperReturnLocation
open Catalog

def test (v : Person) (t d o : Prop) := v=«rabbi-yose-b-chanina» ∧ (t ∧ d ∧ ¬o)

theorem criterion (t d o : Prop) :
    test «rabbi-yose-b-chanina» t d o ∧ ¬test «rabbi-yose-b-chanina» False d o ↔ t ∧ d ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (t d o : Prop) (q : ¬test «rabbi-yose-b-chanina» t d o) :
    test «rabbi-yose-b-chanina» t d False ↔ o ∧ t ∧ d := by
  simp [test] at * <;> grind

end Talmud.KeeperReturnLocation
