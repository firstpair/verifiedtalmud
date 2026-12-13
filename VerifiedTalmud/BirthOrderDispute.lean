import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 19a:17. Rav Pappa limits Rabbi Shimon’s disagreement to a birth after levirate marriage.
MODEL: Test precedence alone, leaving simultaneous events outside both definite orders.
-/
namespace Talmud.BirthOrderDispute
open Catalog

def test (v : Person) (marriage birth : Nat) := v=«rav-pappa» ∧ marriage<birth

theorem criterion (m b k : Nat) (h : test «rav-pappa» m b) :
    test «rav-pappa» (m+k) b ↔ k<b-m := by
  simp [test] at * <;> grind

theorem boundary (m b x y : Nat) (h : test «rav-pappa» m b) :
    ¬test «rav-pappa» (m+x) (b+y) ↔ b-m+y≤x := by
  simp [test] at * <;> grind

end Talmud.BirthOrderDispute
