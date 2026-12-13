import VerifiedTalmud.Catalog

namespace Talmud.RoofGradient
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:1:1.
MODELING: Compare Meir’s height condition for a group of roofs with pairwise tests, holding other conditions fixed. Measure relative elevations by nonnegative integral handbreadths. No transitive closure of adjacent permissions is assumed. -/

def pair (p : Person) (x y : Nat) :=
  p = «rabbi-meir» ∧ x < y+10 ∧ y < x+10

theorem extremes (x y z : Nat) (a : x ≤ y) (b : y ≤ z) :
    (pair «rabbi-meir» x y ∧ pair «rabbi-meir» y z ∧ pair «rabbi-meir» x z)
    ↔ z-x < 10 := by
  simp [pair]
  <;> omega

theorem failure (x : Nat) :
    pair «rabbi-meir» x (x+5) ∧ pair «rabbi-meir» (x+5) (x+10) ∧
      ¬pair «rabbi-meir» x (x+10) := by
  simp [pair]
  <;> omega

theorem bridge (x z : Nat) (a : x ≤ z) :
    (∃ y, pair «rabbi-meir» x y ∧ pair «rabbi-meir» y z) ↔ z-x ≤ 18 := by
  simp only [pair,eq_self,true_and]
  constructor
  · rintro ⟨_,⟨_,_⟩,_,_⟩
    omega
  · intro h
    exact ⟨x+9,by omega⟩

end Talmud.RoofGradient
