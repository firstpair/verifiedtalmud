import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:8:1. Rabbi Shimon allows choosing either widow for levirate marriage while requiring release for the other in the final adult case.
MODEL: Model the options after the adult marriage with no subsequent confirmation of the first bond. Compare only plans with one marriage and one release.
-/
namespace Talmud.AlternativeWidowDispositions
open Catalog

def test (v : Person) (a b x y : Prop) := v=«shimon-bar-yochai» ∧ ((a ∨ b) ∧ ¬(a ∧ b) ∧ (x ↔ b) ∧ (y ↔ a))

theorem criterion (a b x y : Prop) (h : test «shimon-bar-yochai» a b x y) :
    (a ↔ ¬x) ∧ (b ↔ ¬y) ∧ ¬(x ∧ y) := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Prop) (h : test «shimon-bar-yochai» a b x y) :
    test «shimon-bar-yochai» b a y x ∧ ¬test «shimon-bar-yochai» b a x y := by
  simp [test] at * <;> grind

end Talmud.AlternativeWidowDispositions
