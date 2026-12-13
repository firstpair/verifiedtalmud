import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 17b:9. Rabbi Yehuda requires poverty from beginning to end despite renewed poverty.
MODEL: Use a possible wealth interval with inclusive dates and an ordered valuation period.
-/
namespace Talmud.PovertyContinuity
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (a≤b ∧ x≤y ∧ (y<a ∨ b<x))

theorem criterion (a b x y : Nat) (h : a<x) (q : x≤y) (r : y<b) :
    test «rabbi-yehudah-b-ilai» a a x y ∧ test «rabbi-yehudah-b-ilai» b b x y ∧ ¬test «rabbi-yehudah-b-ilai» a b x y := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : a≤b) (q : x≤y) :
    ¬test «rabbi-yehudah-b-ilai» a b x y ↔ x≤b ∧ a≤y := by
  simp [test] at * <;> grind

end Talmud.PovertyContinuity
