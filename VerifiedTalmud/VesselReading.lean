import VerifiedTalmud.Catalog

namespace Talmud.VesselReading
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:7:3.
MODELING: Yose bar Bun distinguishes Ishmael’s use of the verbal inference for vessels from rejection for foods. Model a set of requested applications, including the empty set by convention. -/

def licensed (p : Person) (food : Nat) (vessels : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (food+vessels=vessels)

theorem criterion (food : Nat) (vessels : Nat) : ¬licensed «rabbi-yishmael-b-elisha» food vessels ↔ 0<food := by
  unfold licensed at *
  grind

theorem consequence (food : Nat) (vessels : Nat) (n : Nat) : licensed «rabbi-yishmael-b-elisha» food (vessels+n) ↔ licensed «rabbi-yishmael-b-elisha» food vessels := by
  unfold licensed at *
  grind

end Talmud.VesselReading
