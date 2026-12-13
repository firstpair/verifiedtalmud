import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 27a:12-13. Rav Pappa extends the explanation of Rabbi Shimon’s view to the parallel opinions.
MODEL: Represent the proposed principle by a different-kind admixture implying nullification. Compare whether agreement on an outcome requires agreement on the reason, without settling the later challenge.
-/
namespace Talmud.SharedImpurityReason
open Catalog

def test (v w : Person) (m n : Prop) := v=«rav-pappa» ∧ w=«shimon-bar-yochai» ∧ ((m → n))

theorem criterion (m n : Prop) :
    test «rav-pappa» «shimon-bar-yochai» m n ∧ test «rav-pappa» «shimon-bar-yochai» (¬m) n ↔ n := by
  simp [test,«rav-pappa»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m n : Prop) :
    ¬test «rav-pappa» «shimon-bar-yochai» m n ↔ m ∧ ¬n := by
  simp [test,«rav-pappa»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SharedImpurityReason
