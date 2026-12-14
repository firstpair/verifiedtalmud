import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:1. Rabbi Shimon and a colleague shift the animal tithe boundary from Elul to Tishrei.
MODEL: Compare ordered births around one Elul and the following Tishrei only. Test whether a single boundary separates them.
-/
namespace Talmud.TitheElulPartition
open Catalog

def test (v : Person) (a : Prop) (x y e t : Nat) := v=«shimon-bar-yochai» ∧ (e<t ∧ ((a ∧ x<t ∧ t≤y) ∨ (¬a ∧ x<e ∧ e≤y)))

theorem criterion (x y e t : Nat) (h : e<t) :
    test «shimon-bar-yochai» False x y e t ∧ ¬test «shimon-bar-yochai» True x y e t ↔ x<e ∧ e≤y ∧ y<t := by
  simp [test] at * <;> grind

theorem boundary (x y e t : Nat) (h : e<t) :
    test «shimon-bar-yochai» True x y e t ∧ ¬test «shimon-bar-yochai» False x y e t ↔ e≤x ∧ x<t ∧ t≤y := by
  simp [test] at * <;> grind

end Talmud.TitheElulPartition
