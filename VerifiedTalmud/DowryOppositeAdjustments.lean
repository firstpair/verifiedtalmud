import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 66a:9-10. Cash and ordinary appraised goods receive opposite adjustments in the Mishnah.
MODEL: Scale the illustrated cash uplift and one-fifth appraisal reduction to amounts admitting exact dinar entries. Exclude goods explicitly appraised at market.
-/
namespace Talmud.DowryOppositeAdjustments
open Catalog

def test (c g r : Nat) := 10*r=15*c+8*g

theorem criterion (c g r : Nat) (h : test c g r) :
    r=c+g ↔ 5*c=2*g := by
  simp [test] at * <;> grind

theorem boundary (c g r d : Nat) (h : test c g r) :
    test (c+2*d) (g+5*d) (r+7*d) := by
  simp [test] at * <;> grind

end Talmud.DowryOppositeAdjustments
