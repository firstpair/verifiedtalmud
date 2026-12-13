import VerifiedTalmud.Catalog

namespace Talmud.BoatEdgeDistinction
open Catalog

/- SOURCE: Shabbat 101a:1.
MODELING: For Yehuda's boat dimensions test the inference that only indirect outward transfer explains the asymmetry. Limit the model to outward by the edge and ordinary inward transfer. -/

def direction (p : Person) (outward : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (allowed ↔ outward)

def explanation (outward : Prop) (indirect : Prop) (allowed : Prop) := allowed ↔ outward ∧ indirect

theorem requiredMechanism (outward : Prop) (indirect : Prop) (allowed : Prop) : direction «rabbi-yehudah-b-ilai» outward allowed → explanation outward indirect allowed → allowed → outward ∧ indirect := by
  unfold direction explanation at *
  grind

theorem whyDirectTransferFails (outward : Prop) (indirect : Prop) (allowed : Prop) : ¬(direction «rabbi-yehudah-b-ilai» outward allowed ↔ explanation outward indirect allowed) ↔ outward ∧ ¬indirect := by
  unfold direction explanation at *
  grind

end Talmud.BoatEdgeDistinction
