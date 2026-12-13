import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:9:1. Rabbi Shimon releases the nazir after one blood application rather than after waving.
MODEL: Assume the first application precedes or coincides with waving. Consider the joint release from both restrictions.
-/
namespace Talmud.NazirWavingDelay
open Catalog

def test (v : Person) (r : Prop) (a w t : Nat) := v=«shimon-bar-yochai» ∧ (a≤w ∧ a≤t ∧ (r → w≤t))

theorem criterion (a w t : Nat) :
    test «shimon-bar-yochai» False a w t ∧ ¬test «shimon-bar-yochai» True a w t ↔ a≤t ∧ t<w := by
  simp [test] at * <;> grind

theorem boundary (a w t : Nat) (q : test «shimon-bar-yochai» False a w t) :
    test «shimon-bar-yochai» True a w t ↔ w-a≤t-a := by
  simp [test] at * <;> grind

end Talmud.NazirWavingDelay
