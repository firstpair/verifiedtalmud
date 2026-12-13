import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 11b:7-11. Rabbi Shimon bar Yehotzadak disqualifies the repaired bundle. Two replies separate requiring binding from transferring the sukkah rule.
MODEL: Assume the late correction is not itself a new preparation. Compare the two proposed premises jointly.
-/
namespace Talmud.BindingAlternatives
open Catalog

def test (v : Person) (binding transfer : Prop) := v=«rabbi-shimon-b-yehotsadak» ∧ binding ∧ transfer

theorem restoration (b t : Prop) :
    ¬test «rabbi-shimon-b-yehotsadak» b t ↔ ¬b ∨ ¬t := by
  simp [test] at * <;> grind

theorem identify (b t : Prop) (h : b) :
    ¬test «rabbi-shimon-b-yehotsadak» b t ↔ ¬t := by
  simp [test] at * <;> grind

end Talmud.BindingAlternatives
