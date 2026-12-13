import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 11b:7-9. Rabban Gamliel distinguishes terumah from ordinary leaven where Rabbi Meir and Rabbi Yehuda give uniform schedules.
MODEL: Test permission to eat within numbered hours, separating consumption from the common sixth-hour removal time.
-/
namespace Talmud.ThreeLeavenSchedules
open Catalog

def test (v : Person) (t : Prop) (x : Nat) := 0<x ∧ (v=«rabbi-meir» ∧ x≤5 ∨ v=«rabbi-yehudah-b-ilai» ∧ x≤4 ∨ v=«rabban-gamliel» ∧ (x≤4 ∨ t ∧ x=5))

theorem criterion (t : Prop) (x : Nat) :
    test «rabbi-yehudah-b-ilai» t x → test «rabban-gamliel» t x ∧ test «rabbi-meir» t x := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabban-gamliel»] at * <;> grind

theorem boundary (t : Prop) (x : Nat) :
    test «rabbi-meir» t x ∧ ¬test «rabbi-yehudah-b-ilai» t x ↔ x=5 ∧ (test «rabban-gamliel» t x ↔ t) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabban-gamliel»] at * <;> grind

end Talmud.ThreeLeavenSchedules
