import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 98a:1. Rabbi Yehuda mentions thread clearance and Rabbi Shimon permits return even at ground level.
MODEL: Express clearance in whole thread units and assume only the rabbinic obstacle under discussion.
-/
namespace Talmud.GroundScrollThreshold
open Catalog

def test (v : Person) (d : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 1≤d ∨ v=«shimon-bar-yochai»

theorem criterion (d : Nat) :
    test «shimon-bar-yochai» d ∧ ¬test «rabbi-yehudah-b-ilai» d ↔ d=0 := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (d k : Nat) (q : test «rabbi-yehudah-b-ilai» d) :
    ¬test «rabbi-yehudah-b-ilai» (d-k) ∧ test «shimon-bar-yochai» (d-k) ↔ d≤k ∧ 0<k := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.GroundScrollThreshold
