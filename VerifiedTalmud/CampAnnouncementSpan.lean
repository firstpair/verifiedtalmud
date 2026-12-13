import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 13b:25. Rabbi Eliezer the Great describes an announcement throughout a twelve by twelve mil camp.
MODEL: Test coverage by a single axis-aligned rectangle measured from the same corner in whole mil.
-/
namespace Talmud.CampAnnouncementSpan
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (12≤x ∧ 12≤y)

theorem criterion (x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x y) :
    2*x+2*y≤48 ↔ x=12 ∧ y=12 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : x+y=24) :
    ¬test «rabbi-eliezer-b-hyrcanus» x y ↔ x≠y := by
  simp [test] at * <;> grind

end Talmud.CampAnnouncementSpan
