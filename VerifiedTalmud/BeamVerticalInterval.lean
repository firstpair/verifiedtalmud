import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:3:6. Rabbi Yose son of Rabbi Yehuda permits aligning two beams within upper and lower bounds.
MODEL: Use six handbreadths per cubit and ordered heights, testing only the height condition.
-/
namespace Talmud.BeamVerticalInterval
open Catalog

def test (v : Person) (l u : Nat) := v=«rabbi-yose-b-yehudah» ∧ (10≤l ∧ l≤u ∧ u≤120)

theorem criterion (l u : Nat) (h : test «rabbi-yose-b-yehudah» l u) :
    u-l≤110 ∧ (u-l=110 ↔ l=10 ∧ u=120) := by
  simp [test] at * <;> grind

theorem boundary (l u k : Nat) (h : test «rabbi-yose-b-yehudah» l u) :
    test «rabbi-yose-b-yehudah» (l+k) (u+k) ↔ k≤120-u := by
  simp [test] at * <;> grind

end Talmud.BeamVerticalInterval
