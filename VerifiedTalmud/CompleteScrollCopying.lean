import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 18b:10-12. The passage invokes Rav’s complete reading requirement and distinguishes reading a finished source while writing another copy.
MODEL: Track written verses available before each reading. Ignore intention and all other requirements held fixed.
-/
namespace Talmud.CompleteScrollCopying
open Catalog

def test (v : Person) (total written : Nat) (sourceReady : Prop) := v=«rav» ∧ (sourceReady ∨ total≤written)

theorem criterion (t w : Nat) :
    test «rav» t w True ∧ ¬test «rav» t w False ↔ w<t := by
  simp [test] at * <;> grind

theorem boundary (t w k : Nat) :
    test «rav» t (w+k) False ↔ t-w≤k := by
  simp [test] at * <;> grind

end Talmud.CompleteScrollCopying
