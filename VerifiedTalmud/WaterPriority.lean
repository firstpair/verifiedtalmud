import VerifiedTalmud.Catalog

namespace Talmud.WaterPriority
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:5:4.
MODELING: Yohanan attributes the laundry priority to Yose’s classification as a necessity. Test the disputed priority when the two allotments cannot both be satisfied. Use positive symbolic water quantities only for the competing claims. -/

def conflict (p : Person) (water : Nat) (laundry : Nat) (other : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (laundry≤water ∧ other≤water ∧ water<laundry+other)

theorem criterion (water : Nat) (laundry : Nat) (other : Nat) : conflict «rabbi-yochanan-b-napacha» water laundry other ↔ max laundry other≤water ∧ water<laundry+other := by
  simp [conflict]; omega

theorem consequence (water : Nat) (laundry : Nat) (other : Nat) (h : conflict «rabbi-yochanan-b-napacha» water laundry other) : ¬conflict «rabbi-yochanan-b-napacha» (water+1) laundry other ↔ water+1=laundry+other := by
  unfold conflict at *
  grind

end Talmud.WaterPriority
