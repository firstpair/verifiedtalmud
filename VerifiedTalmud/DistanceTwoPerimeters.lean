import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 94b:10-11. Rava distinguishes the place of eating from the place of performance in two traditions about Rabbi Eliezer.
MODEL: The first index selects the eating-area reading in Rava’s comparison and the second Rabbi Yose son of Rabbi Yehuda’s performance-area reading. Assume the latter area lies within the former. Track distance alone.
-/
namespace Talmud.DistanceTwoPerimeters
open Catalog

def test (v : Person) (e p : Prop) := (p → e) ∧ (v=«rava» ∧ ¬e ∨ v=«rabbi-yose-b-yehudah» ∧ ¬p)

theorem criterion (e p : Prop) :
    test «rabbi-yose-b-yehudah» e p ∧ ¬test «rava» e p ↔ e ∧ ¬p := by
  simp [test,«rava»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (e p : Prop) :
    (test «rava» e p ∧ ¬test «rabbi-yose-b-yehudah» e p) ↔ False := by
  simp [test,«rava»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.DistanceTwoPerimeters
