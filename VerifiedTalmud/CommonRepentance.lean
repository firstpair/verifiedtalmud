import VerifiedTalmud.Catalog

namespace Talmud.CommonRepentance
open Catalog

/- SOURCE: Yoma 86a:6.
MODELING: Eleazar ben Azaryah’s distinction between three branches and one common requirement. Count occurrences separately from kinds. -/

def scheme (p : Person) (branches : Nat) (shared : Nat) (total : Nat) := p=«rabbi-elazar-b-azaryah» ∧ branches=3 ∧ shared=1 ∧ total=branches+shared

theorem countingDistinction (branches : Nat) (shared : Nat) (total : Nat) : scheme «rabbi-elazar-b-azaryah» branches shared total → total=4 ∧ branches<total := by
  unfold scheme at *
  grind

theorem repeatedRequirement (branches : Nat) (shared : Nat) (total : Nat) : scheme «rabbi-elazar-b-azaryah» branches shared total → branches+branches=total+2 := by
  unfold scheme at *
  grind

end Talmud.CommonRepentance
