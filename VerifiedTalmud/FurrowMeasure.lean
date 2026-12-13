import VerifiedTalmud.Catalog

namespace Talmud.FurrowMeasure
open Catalog

/- SOURCE: Niddah 57a:11.
MODELING: Compare four and five se’ah of sowing area on the plowed-field rule. Use the English hundred-by-hundred expansion to derive 2500 square cubits per se’ah. Assume the same area conversion for Yose without fixing shape. -/

def covered (p : Person) (area : Nat) :=
 p=«rabbi-yose-b-chalafta» ∧ area≤5*2500

theorem difference (a : Nat) : covered «rabbi-yose-b-chalafta» a ∧ ¬a≤100*100 ↔ 10000<a ∧ a≤12500 := by
  unfold covered at *
  grind

theorem extent (x : Nat) : covered «rabbi-yose-b-chalafta» (100*(100+x)) ↔ x≤25 := by
  unfold covered at *
  grind

end Talmud.FurrowMeasure
