import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:14-15. Reports through Rabbi Yehoshua ben Levi contrast one in sixty with one in a hundred by including or excluding forearm bones.
MODEL: Accept the bracketed parallel and hold total ram weight fixed in exact units, without deciding the legal threshold.
-/
namespace Talmud.ForearmRatioReconstruction
open Catalog

def test (v : Person) (m b t : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (60*(m+b)=t ∧ 100*m=t)

theorem criterion (m b t : Nat) (h : test «rabbi-yehoshua-b-levi» m b t) :
    2*m=3*b ∧ t=150*b := by
  simp [test] at * <;> grind

theorem boundary (m b t u : Nat) (h : test «rabbi-yehoshua-b-levi» m b t) (k : test «rabbi-yehoshua-b-levi» u b t) :
    m=u ∧ (b=0 ↔ t=0) := by
  simp [test] at * <;> grind

end Talmud.ForearmRatioReconstruction
