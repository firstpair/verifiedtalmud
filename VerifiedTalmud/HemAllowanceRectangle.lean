import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 29a:2. Rabbi Shimon excludes the hem from the three by three cloth measure while the Sages take exact dimensions including it.
MODEL: Count entire fingerbreadths for this comparison. Treat the two edge allowances independently and distinguish susceptibility from actual impurity.
-/
namespace Talmud.HemAllowanceRectangle
open Catalog

def test (v : Person) (countHem : Prop) (x y a b : Nat) := v=«shimon-bar-yochai» ∧ ((countHem ∧ 3≤x ∧ 3≤y) ∨ (3+a≤x ∧ 3+b≤y))

theorem criterion (x y a b : Nat) (h : test «shimon-bar-yochai» True x y a b) :
    ¬test «shimon-bar-yochai» False x y a b ↔ x-3<a ∨ y-3<b := by
  simp [test] at * <;> grind

theorem boundary (x y a b k : Nat) :
    test «shimon-bar-yochai» False (x+k) (y+k) a b ↔ max (3+a-x) (3+b-y)≤k := by
  simp [test] <;> omega

end Talmud.HemAllowanceRectangle
