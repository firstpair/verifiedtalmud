import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 40a:16. Rabbi counts both nightly returners and herds returning with the first rains as domestic.
MODEL: Compare the earlier nightly criterion with Rabbi’s on the three listed seasonal patterns only.
-/
namespace Talmud.SeasonalHerdGap
open Catalog

def test (v : Person) (n s r : Prop) := v=«rabi» ∧ (n ∨ (r ∧ s))

theorem criterion (n s : Prop) :
    test «rabi» n s True ∧ ¬test «rabi» n s False ↔ s ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (n s : Prop) :
    ¬test «rabi» n s True ∧ ¬test «rabi» n s False ↔ ¬n ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.SeasonalHerdGap
