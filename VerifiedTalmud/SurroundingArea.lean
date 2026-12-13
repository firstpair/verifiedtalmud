import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:5:10. The anonymous measurement is four cubits. Rabbi gives fifty.
MODEL: Compare points along a line from the site. Assume inclusive radii in whole cubits, without specifying a two-dimensional shape.
-/
namespace Talmud.SurroundingArea
open Catalog

def excluded (v : Person) (d : Nat) := v = «rabi» ∧ d ≤ 50

theorem extra (d : Nat) :
    (excluded «rabi» d ∧ ¬ d ≤ 4) ↔ 5 ≤ d ∧ d ≤ 50 := by
  simp [excluded]
  omega

theorem overlap (d : Nat) :
    (∃ x y, x+y = d ∧ excluded «rabi» x ∧ excluded «rabi» y) ↔ d ≤ 100 := by
  simp only [excluded,eq_self,true_and]
  constructor
  · rintro ⟨x,y,h⟩
    omega
  · exact fun h => ⟨min d 50,d-50,by omega⟩

theorem boundary (x y : Nat) (a : excluded «rabi» x) (b : excluded «rabi» y) (d : x+y = 100) :
    x = 50 ∧ y = 50 := by
  unfold excluded at *
  omega

end Talmud.SurroundingArea
