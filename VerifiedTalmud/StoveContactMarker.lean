import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 48b:6-9. Rabbi Meir distinguishes contact from airspace for attached receptacles while Rabbi Shimon declares purity.
MODEL: Compare full identity with the stove and an additional contact-only decree. Rabbi Shimon supplies the baseline with neither extension.
-/
namespace Talmud.StoveContactMarker
open Catalog

def test (v : Person) (i c d : Prop) := ((v=«rabbi-meir» ∨ v=«shimon-bar-yochai») ∧ i) ∨ (v=«rabbi-meir» ∧ c ∧ d)

theorem criterion (i d : Prop) :
    test «rabbi-meir» i True d ∧ ¬test «rabbi-meir» i False d ↔ ¬i ∧ d := by
  simp [test] at * <;> grind

theorem boundary (i c d : Prop) :
    test «rabbi-meir» i c d ∧ ¬test «shimon-bar-yochai» i c d ↔ ¬i ∧ c ∧ d := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.StoveContactMarker
