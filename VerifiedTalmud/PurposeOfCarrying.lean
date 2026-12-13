import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 94b:1. Rava explains Rabbi Shimon’s liability for transporting a hoe to dig or a scroll to read.
MODEL: Contrast intended use alone with a proposed extra requirement to improve the object as well. Treat use u as the common positive purpose and improvement i as the proposed further condition, without classifying other reasons for carrying.
-/
namespace Talmud.PurposeOfCarrying
open Catalog

def test (v w : Person) (u i r : Prop) := v=«rava» ∧ w=«shimon-bar-yochai» ∧ (u ∧ (r → i))

theorem criterion (u i : Prop) :
    test «rava» «shimon-bar-yochai» u i False ∧ ¬test «rava» «shimon-bar-yochai» u i True ↔ u ∧ ¬i := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (u r : Prop) :
    (test «rava» «shimon-bar-yochai» u True r ↔ test «rava» «shimon-bar-yochai» u False r) ↔ ¬u ∨ ¬r := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PurposeOfCarrying
