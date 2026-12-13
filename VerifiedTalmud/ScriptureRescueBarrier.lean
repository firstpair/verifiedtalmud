import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:3:5. Rabbi Shimon’s principle about rabbinic restrictions is invoked in the rescue of sacred writings.
MODEL: Compare a rabbinic impediment r and a separate possible impediment b. Only the former is displaced for scriptures s. This tracks the inference’s limit and supplies no practical safety ruling.
-/
namespace Talmud.ScriptureRescueBarrier
open Catalog

def test (v : Person) (s r b : Prop) := v=«shimon-bar-yochai» ∧ (¬b ∧ (r → s))

theorem criterion (r b : Prop) :
    test «shimon-bar-yochai» True r b ∧ ¬test «shimon-bar-yochai» False r b ↔ r ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (s r b : Prop) (q : test «shimon-bar-yochai» s r b) :
    test «shimon-bar-yochai» s True b ↔ s := by
  simp [test] at * <;> grind

end Talmud.ScriptureRescueBarrier
