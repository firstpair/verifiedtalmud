import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 25b:5. The proposed account distinguishes Rabbi Shimon’s external condition from one depending on oneself.
MODEL: Use the father’s approval case and test this suggested distinction alone.
-/
namespace Talmud.ExternalChoice
open Catalog

def test (v : Person) (external approval : Prop) := v=«shimon-bar-yochai» ∧ external ∧ approval

theorem sensitivity (e : Prop) :
    ¬(test «shimon-bar-yochai» e True ↔ test «shimon-bar-yochai» e False) ↔ e := by
  simp [test] at * <;> grind

theorem unique (e a : Prop) :
    (test «shimon-bar-yochai» True a ∧ test «shimon-bar-yochai» e True) ↔ test «shimon-bar-yochai» e a := by
  simp [test] at * <;> grind

end Talmud.ExternalChoice
