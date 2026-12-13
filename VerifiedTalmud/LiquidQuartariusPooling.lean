import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 8:1:16. Rabbi Shimon defends one combined liquid measure against the Sages’ objection about honey and vinegar.
MODEL: Represent a quartarius in q positive subunits and add disjoint amounts without loss. Compare a combined total against separate single-liquid tests rather than imputing specific measures to the Sages.
-/
namespace Talmud.LiquidQuartariusPooling
open Catalog

def test (v : Person) (q x y : Nat) := v=«shimon-bar-yochai» ∧ (0<q ∧ q≤x+y)

theorem criterion (q x y : Nat) (h : 0<q) :
    test «shimon-bar-yochai» q x y ∧ ¬test «shimon-bar-yochai» q x 0 ∧ ¬test «shimon-bar-yochai» q 0 y ↔ x<q ∧ q-x≤y ∧ y<q := by
  simp [test] at * <;> omega

theorem boundary (q x y : Nat) (h : test «shimon-bar-yochai» q x y) :
    (2*x≥q ∨ 2*y≥q) ∧ (x+y=q → q-x=y) := by
  simp [test] at * <;> omega

end Talmud.LiquidQuartariusPooling
