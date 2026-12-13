import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 76a:8. Rabbi Shimon explains combination of adjacent pairs of materials by suitability for a common seat.
MODEL: Encode only the three explicitly listed pairs using the distinct square side thresholds three through six as identifiers, in either order. Absence from this list is not a legal prohibition against other pairs.
-/
namespace Talmud.PatchPairNontransitivity
open Catalog

def test (v : Person) (a b : Prop) (x y : Nat) := v=«shimon-bar-yochai» ∧ (a ∧ b ∧ 3≤min x y ∧ max x y≤6 ∧ (x+1=y ∨ y+1=x))

theorem criterion (a b : Prop) (x y : Nat) (q : test «shimon-bar-yochai» a b x y) :
    test «shimon-bar-yochai» b a y x ∧ x≠y ∧ 7≤x+y ∧ x+y≤11 := by
  simp [test] at * <;> grind

theorem boundary (x y z : Nat) (h : test «shimon-bar-yochai» True True x y) (k : test «shimon-bar-yochai» True True y z) :
    ¬test «shimon-bar-yochai» True True x z := by
  simp [test] at * <;> grind

end Talmud.PatchPairNontransitivity
