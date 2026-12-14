import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 19b:13. Rabbi Yehuda distinguishes monetary conditions from Rabbi Meir’s invalidation.
MODEL: Test whether an ordinarily binding obligation survives the attempted waiver. Treat each component independently and assume no effect on the betrothal itself.
-/
namespace Talmud.PecuniaryWaiverBoundary
open Catalog

def test (v : Person) (m c : Prop) := c ∧ (v=«rabbi-meir» ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬m)

theorem criterion (m c : Prop) :
    test «rabbi-meir» m c ∧ ¬test «rabbi-yehudah-b-ilai» m c ↔ c ∧ m := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (m n : Prop) :
    (test «rabbi-meir» m True ∧ test «rabbi-meir» n True) ∧ ¬(test «rabbi-yehudah-b-ilai» m True ↔ test «rabbi-yehudah-b-ilai» n True) ↔ ¬(m ↔ n) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.PecuniaryWaiverBoundary
