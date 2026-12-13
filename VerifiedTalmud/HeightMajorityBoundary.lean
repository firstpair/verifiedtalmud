import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:6:2. Rabbi Yose ben Hanina’s formulation concerns a majority of the height.
MODEL: Represent only a strict majority of the specified height in integral subdivisions. Distinguish this from other dimensions and do not infer practical procedures.
-/
namespace Talmud.HeightMajorityBoundary
open Catalog

def test (v : Person) (c h : Nat) := v=«rabbi-yose-b-chanina» ∧ (c≤h ∧ 2*c>h)

theorem criterion (c h : Nat) (q : c≤h) :
    ¬test «rabbi-yose-b-chanina» c h ∧ ¬test «rabbi-yose-b-chanina» (h-c) h ↔ 2*c=h := by
  simp [test] at * <;> grind

theorem boundary (c h : Nat) (q : c≤h) :
    test «rabbi-yose-b-chanina» (2*c) (2*h) ↔ test «rabbi-yose-b-chanina» c h := by
  simp [test] at * <;> grind

end Talmud.HeightMajorityBoundary
