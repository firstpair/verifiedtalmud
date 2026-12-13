import VerifiedTalmud.Catalog

namespace Talmud.FridayLaundry
open Catalog

/- SOURCE: Taanit 29b:9.
MODELING: For the Friday fast, isolate the late permission following a missed Thursday. The censure has alternate attributions. -/

def late (hour : Nat) (mincha : Nat) (missed : Prop) := missed ∧ mincha≤hour

theorem firstOpening (hour : Nat) (mincha : Nat) (missed : Prop) : ¬late hour mincha missed ∧ late (hour+1) mincha missed ↔ missed ∧ mincha=hour+1 := by
  unfold late at *
  grind

theorem stableOpening (hour : Nat) (mincha : Nat) (extra : Nat) (missed : Prop) : late hour mincha missed → late (hour+extra) mincha missed := by
  unfold late at *
  grind

end Talmud.FridayLaundry
