import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 55a:13-16. Ulla denies Torah-level efficacy and Rav Yehuda affirms it. Ulla explains a concession where the theft was unknown.
MODEL: Hold despair and the offering fixed. Compare both Torah baselines with the unknown-only rule.
-/
namespace Talmud.DespairAcquisition
open Catalog

def test (v : Person) (known : Prop) := (¬known ↔ v=«rav-yehudah-b-yechezkel»)

theorem agreement (k : Prop) :
    test «ulla» k ↔ ¬test «rav-yehudah-b-yechezkel» k := by
  simp [test,«ulla»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem identify (k : Prop) :
    (test «rav-yehudah-b-yechezkel» k ∧ test «ulla» (¬k)) ↔ ¬k := by
  simp [test,«ulla»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.DespairAcquisition
