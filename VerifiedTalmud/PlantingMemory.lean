import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 54a:1-4. The Gemara explains Rabbi Meir’s alternative reason by a Sabbath falling on the last day that counts for a year.
MODEL: Use the thirty-day example as an inclusive calendar threshold. Test memorability rather than penalty.
-/
namespace Talmud.PlantingMemory
open Catalog

def test (v : Person) (days : Nat) := v=«rabbi-meir» ∧ 30≤days

theorem pivotal (d : Nat) :
    (test «rabbi-meir» d ∧ ¬test «rabbi-meir» (d-1)) ↔ d=30 := by
  simp [test] at * <;> omega

theorem longerDelay (d k : Nat) (h : test «rabbi-meir» d) :
    ¬test «rabbi-meir» (d-k) ↔ d-30<k := by
  simp [test] at * <;> omega

end Talmud.PlantingMemory
