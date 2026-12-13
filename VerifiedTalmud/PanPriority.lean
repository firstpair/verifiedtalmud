import VerifiedTalmud.Catalog

namespace Talmud.PanPriority
open Catalog

/- SOURCE: Yoma 47a:7–8.
MODELING: Model the coal pan’s priority by greater weight or heat at equal weights. The case attributed to Yishmael ben Kimhit tests the tie, without assigning his measurements to every person. -/

def panPriority (p : Person) (pan : Nat) (spoon : Nat) (hotter : Prop) := p=«rabbi-yishmael-b-kimhit» ∧ (spoon<pan ∨ (spoon=pan ∧ hotter))

theorem criterion (pan : Nat) (spoon : Nat) : panPriority «rabbi-yishmael-b-kimhit» pan spoon True ∧ ¬panPriority «rabbi-yishmael-b-kimhit» pan spoon False ↔ pan=spoon := by
  unfold panPriority at *
  grind

theorem consequence (pan : Nat) (spoon : Nat) (hotter : Prop) (k : Nat) : panPriority «rabbi-yishmael-b-kimhit» (pan+k) (spoon+k) hotter ↔ panPriority «rabbi-yishmael-b-kimhit» pan spoon hotter := by
  unfold panPriority at *
  grind

end Talmud.PanPriority
