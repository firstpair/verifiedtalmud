import VerifiedTalmud.Catalog

namespace Talmud.FloodedArea
open Catalog

/- SOURCE: Eruvin 24b:2–3.
MODELING: Hold usability fixed. The deep-water area is given in integral subdivisions of one beit se’a. The anonymous rejection removes Ashi’s proposed area restriction. Count disjoint deep patches additively. -/

def permitted (p : Option Person) (scale deep : Nat) :=
  p≠some «rav-ashi» ∨ deep≤2*scale

theorem combine (s a b : Nat) (ha : permitted (some «rav-ashi») s a) (_hb : permitted (some «rav-ashi») s b) : (permitted none s (a+b) ∧ ¬permitted (some «rav-ashi») s (a+b)) ↔ 2*s-a<b := by
  simp [permitted] at *; omega

theorem refine (s n : Nat) : permitted (some «rav-ashi») (2*s) (2*n) ↔ permitted (some «rav-ashi») s n := by
  simp [permitted]; omega

end Talmud.FloodedArea
