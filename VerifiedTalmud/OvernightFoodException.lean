import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:4-5. The discussion qualifies Rabbi Shimon ben Yohai’s list by excluding a retained root or peel even though sealing alone does not help.
MODEL: Track only the scope of the historical statement for the listed foods, not any medical or dietary conclusion. Overnight storage is fixed and the seal is held irrelevant.
-/
namespace Talmud.OvernightFoodException
open Catalog

def test (v : Person) (r p : Prop) := v=«shimon-bar-yochai» ∧ (¬r ∧ ¬p)

theorem criterion (r p : Prop) :
    ¬test «shimon-bar-yochai» r p ∧ test «shimon-bar-yochai» False p ↔ r ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (r p : Prop) :
    ¬test «shimon-bar-yochai» r False ∧ ¬test «shimon-bar-yochai» False p ↔ r ∧ p := by
  simp [test] at * <;> grind

end Talmud.OvernightFoodException
