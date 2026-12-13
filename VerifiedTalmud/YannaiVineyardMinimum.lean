import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 14a:7. Rabbi Zeira suggests a minimal two against two plus one layout for Rabbi Yannai’s reported vineyards.
MODEL: Assume disjoint plots and compare a five-vine minimum with additional plantings.
-/
namespace Talmud.YannaiVineyardMinimum
open Catalog

def test (v w : Person) (n x t : Nat) := v=«rav-zera» ∧ w=«rabbi-yannai» ∧ t=(2+2+1)*n+x

theorem criterion (x t : Nat) (h : test «rav-zera» «rabbi-yannai» 400 x t) :
    2000≤t ∧ (t=2000 ↔ x=0) := by
  simp [test,«rav-zera»,«rabbi-yannai»] at * <;> grind

theorem boundary (n x t : Nat) (h : test «rav-zera» «rabbi-yannai» n x t) :
    t<5*(n+1) ↔ x<5 := by
  simp [test,«rav-zera»,«rabbi-yannai»] at * <;> grind

end Talmud.YannaiVineyardMinimum
