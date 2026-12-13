import VerifiedTalmud.Catalog

namespace Talmud.CityTree
open Catalog

/- SOURCE: Eruvin 32b:3–10.
MODELING: For an otherwise accessible public-domain tree at twilight compare Rava’s city exception with the four-cubit objection and Isaac son of Mesharshiya’s leaning branch. Restrict the height question to strictly above or below ten. -/

def blocked (p : Person) (city : Prop) (height reach : Nat) :=
 p=rava ∧ ¬city ∧ 10<height ∧ 4<reach

theorem projection (h r : Nat) (k : h>10) : blocked rava False h r ↔ r≥5 := by
  unfold blocked at *
  grind

theorem cityGap (h r : Nat) : (blocked rava False h r ∧ ¬blocked rava True h r) ↔ 11≤h ∧ 5≤r := by
  unfold blocked at *
  grind

end Talmud.CityTree
