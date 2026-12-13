import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:8:2. Meir denies that transfer of title removes the tithe, whereas Yehuda and Shimon recognize exemption.
MODEL: Hold land and produce conditions fixed. Track only a transfer of the kind discussed.
-/
namespace Talmud.TitheTitleTransfer
open Catalog

def test (v : Person) (original transferred : Prop) := original ∧ (v=«rabbi-meir» ∨ (v=«rabbi-yehudah-b-ilai» ∨ v=«shimon-bar-yochai») ∧ ¬transferred)

theorem criterion (o t : Prop) :
    test «rabbi-meir» o t ∧ ¬test «rabbi-yehudah-b-ilai» o t ∧ ¬test «shimon-bar-yochai» o t ↔ o ∧ t := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (o t : Prop) :
    (test «rabbi-meir» o t ↔ test «rabbi-yehudah-b-ilai» o t) ↔ (test «rabbi-meir» o t ↔ test «shimon-bar-yochai» o t) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TitheTitleTransfer
