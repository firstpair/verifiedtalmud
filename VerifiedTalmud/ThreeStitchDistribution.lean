import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 19a:20. Rav’s three sinew stitches are qualified by Rav Nahman’s three-part distribution.
MODEL: At the exact minimum of three model each region by its nonnegative count, excluding linen.
-/
namespace Talmud.ThreeStitchDistribution
open Catalog

def test (v : Person) (a b c : Nat) := a+b+c=3 ∧ (v=«rav» ∨ v=«rav-nachman-b-yaakov» ∧ 0<a ∧ 0<b ∧ 0<c)

theorem criterion (a b c : Nat) :
    test «rav-nachman-b-yaakov» a b c ↔ a=1 ∧ b=1 ∧ c=1 := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rav» a b c) :
    ¬test «rav-nachman-b-yaakov» a b c ↔ 2≤a ∨ 2≤b ∨ 2≤c := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.ThreeStitchDistribution
