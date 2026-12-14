import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 49b:8. Rav Huna son of Rav Yehoshua includes the daily order where the response treats it as preferred.
MODEL: Compare the force of the sequence for two distinct stages, using an alternative that preserves validity despite inversion. Only ordering is tested.
-/
namespace Talmud.DailyServiceSequence
open Catalog

def test (v : Person) (p : Prop) (x y : Nat) := v=«rav-huna-b-r-yehoshua» ∧ (x≠y ∧ (p ∨ x<y))

theorem criterion (x y : Nat) :
    test «rav-huna-b-r-yehoshua» True x y ∧ ¬test «rav-huna-b-r-yehoshua» False x y ↔ y<x := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (q : test «rav-huna-b-r-yehoshua» False x y) :
    test «rav-huna-b-r-yehoshua» True y x ∧ ¬test «rav-huna-b-r-yehoshua» False y x := by
  simp [test] at * <;> grind

end Talmud.DailyServiceSequence
