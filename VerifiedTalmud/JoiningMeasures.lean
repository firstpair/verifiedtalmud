import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 81a:3-4. Rav Ḥisda identifies Rabbi Yehoshua’s equal-type and equal-measure rule.
MODEL: Use symbolic identifiers for impurity type and measure. Test combinability alone.
-/
namespace Talmud.JoiningMeasures
open Catalog

def test (v : Person) (kind size other measure : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ kind=other ∧ size=measure

theorem transitive (a b c d e f : Nat) (h : test «rabbi-yehoshua-b-hananyah» a b c d) (k : test «rabbi-yehoshua-b-hananyah» c d e f) :
    test «rabbi-yehoshua-b-hananyah» a b e f := by
  simp [test] at * <;> omega

theorem projection (a b c d : Nat) (h : test «rabbi-yehoshua-b-hananyah» a b c d) :
    test «rabbi-yehoshua-b-hananyah» a b c (d+1) ↔ test «rabbi-yehoshua-b-hananyah» (a+1) b c d := by
  simp [test] at * <;> omega

end Talmud.JoiningMeasures
