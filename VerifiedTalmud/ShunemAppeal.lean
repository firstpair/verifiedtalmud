import VerifiedTalmud.Catalog

namespace Talmud.ShunemAppeal
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:2:9.
MODELING: Samuel bar Nahman’s exposition of the plea. Make the a fortiori bridge explicit. It licenses a requested conclusion, not a historical judgment. -/

def bridge (p : Person) (restored : Prop) (greater : Prop) (spared : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (restored ∧ greater → spared)

theorem forceOfPrecedent (restored : Prop) (greater : Prop) (spared : Prop) : bridge «rabbi-shmuel-b-nahmani» restored greater spared → restored → greater → spared := by
  unfold bridge at *
  grind

theorem missingPremise (restored : Prop) (greater : Prop) (spared : Prop) : restored → ¬spared → (bridge «rabbi-shmuel-b-nahmani» restored greater spared ↔ ¬greater) := by
  unfold bridge at *
  grind

end Talmud.ShunemAppeal
