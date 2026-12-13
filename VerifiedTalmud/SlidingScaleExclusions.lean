import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 9a:10-11. Rabbi Shimon excludes the anointed priest from the sanctuary case while the court remains exempt.
MODEL: Compare testimony or utterance to sanctuary impurity. Treat court and anointed priest as mutually exclusive categories.
-/
namespace Talmud.SlidingScaleExclusions
open Catalog

def test (v : Person) (c p s : Prop) := v=«shimon-bar-yochai» ∧ (¬c ∧ ¬(p ∧ s))

theorem criterion (c p : Prop) :
    test «shimon-bar-yochai» c p False ∧ ¬test «shimon-bar-yochai» c p True ↔ ¬c ∧ p := by
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    ¬test «shimon-bar-yochai» c p True ∧ ¬test «shimon-bar-yochai» c p False ↔ c := by
  simp [test] at * <;> grind

end Talmud.SlidingScaleExclusions
