import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:26. Rava’s exemption is explained using Rabbi Shimon’s purpose requirement.
MODEL: Consider only liability for carrying the child itself. Distinguish an otherwise complete act from its own-purpose condition.
-/
namespace Talmud.CarryingPurposeGround
open Catalog

def test (v w : Person) (a p l : Prop) := v=«rava» ∧ w=«shimon-bar-yochai» ∧ ((l ↔ a ∧ p))

theorem criterion (a p : Prop) :
    test «rava» «shimon-bar-yochai» a p False ∧ ¬test «rava» «shimon-bar-yochai» a True False ↔ a ∧ ¬p := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p l : Prop) :
    (∀ a, test «rava» «shimon-bar-yochai» a p l) ↔ ¬p ∧ ¬l := by
  constructor
  · intro h
    have u := h False
    have t := h True
    simp [test] at u t <;> grind
  · simp [test] <;> grind

end Talmud.CarryingPurposeGround
