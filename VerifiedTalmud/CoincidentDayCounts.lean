import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 3:4:5. Rabbi Akiva counts the Sabbath and Yom Kippur separately and Rabbi Yishmael counts once.
MODEL: Model independent cases of one inadvertent labor each, separating overlapping dates from single grounds. Do not combine them with the eating count.
-/
namespace Talmud.CoincidentDayCounts
open Catalog

def test (v : Person) (s o t : Nat) := v=«rabbi-akiva» ∧ t=s+2*o ∨ v=«rabbi-yishmael-b-elisha» ∧ t=s+o

theorem criterion (s o x y : Nat) (h : test «rabbi-akiva» s o x) (k : test «rabbi-yishmael-b-elisha» s o y) :
    x-y=o ∧ (x=y ↔ o=0) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (s o x y : Nat) (h : test «rabbi-akiva» s o x) (k : test «rabbi-yishmael-b-elisha» s o y) :
    x≤2*y ∧ (x=2*y ↔ s=0) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.CoincidentDayCounts
