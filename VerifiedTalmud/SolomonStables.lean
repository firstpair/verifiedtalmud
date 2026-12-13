import VerifiedTalmud.Catalog

namespace Talmud.SolomonStables
open Catalog

/- SOURCE: Sanhedrin 21b:13.
MODELING: Rav Yehuda proposes two ways to assign the counts in the verses about Solomon to buildings and stalls per building. These are textual reconstructions only. -/

def reading (speaker owner : Person) (buildings stalls : Nat) :=
 speaker=«rav-yehudah-b-yechezkel» ∧ owner=«king-solomon» ∧
 ((buildings=40000 ∧ stalls=4000) ∨ (buildings=4000 ∧ stalls=40000))

theorem total (a b : Nat) (h : reading «rav-yehudah-b-yechezkel» «king-solomon» a b) : a*b=160000000 := by
  unfold reading at *; grind

theorem swap (a b : Nat) (h : reading «rav-yehudah-b-yechezkel» «king-solomon» a b) : reading «rav-yehudah-b-yechezkel» «king-solomon» b a ∧ a≠b := by
  unfold reading at *
  grind

end Talmud.SolomonStables
