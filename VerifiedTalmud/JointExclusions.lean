import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 93a:2-4. The three readings differ over equal partners acting jointly when both can perform alone or neither can.
MODEL: Test liability only in these two symmetric cases, excluding split steps and court instruction.
-/
namespace Talmud.JointExclusions
open Catalog

def test (v : Person) (bothCan : Prop) := v=«rabbi-meir» ∨ (v=«rabbi-yehudah-b-ilai» ∧ ¬bothCan)

theorem lower (b : Prop) :
    (test «rabbi-yehudah-b-ilai» b ↔ test «shimon-bar-yochai» b) ↔ b := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem upper (b : Prop) :
    (test «rabbi-yehudah-b-ilai» b ↔ test «rabbi-meir» b) ↔ ¬b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.JointExclusions
