import VerifiedTalmud.Catalog

namespace Talmud.RearwardDistance
open Catalog

/- SOURCE: Yoma 75b:13–14.
MODELING: Rabba bar bar Hana gives the camp length. Assume linear travel to the rear only. Measure from the front in equal units per parasang without adding any distance outside camp. -/

def travel (p : Person) (u pos : Nat) := if p=«rabbah-bar-bar-chanah» then 3*u-pos else 0

theorem length (u x : Nat) (h : x≤3*u) : x+travel «rabbah-bar-bar-chanah» u x=3*u := by
  simp [travel]; omega

theorem front (u x : Nat) (h : 0<u) : travel «rabbah-bar-bar-chanah» u x=3*u ↔ x=0 := by
  simp [travel]; omega

end Talmud.RearwardDistance
