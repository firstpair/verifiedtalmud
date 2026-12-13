import VerifiedTalmud.Catalog

namespace Talmud.VesselLane
open Catalog

/- SOURCE: Bava Batra 85a:1–2.
MODELING: Pappa distinguishes a genuine public thoroughfare from a side lane called public only in a broad sense. Test acquisition by vessel on this distinction alone. -/

def vesselLane (p : Person) (publicLabel : Prop) (lane : Prop) := p=«rav-pappa» ∧ (¬publicLabel ∨ lane)

theorem criterion (publicLabel : Prop) (lane : Prop) : publicLabel ∧ vesselLane «rav-pappa» publicLabel lane ↔ publicLabel ∧ lane := by
  unfold vesselLane at *
  grind

theorem consequence (lane : Prop) : (vesselLane «rav-pappa» True lane ↔ vesselLane «rav-pappa» False lane) ↔ lane := by
  unfold vesselLane at *
  grind

end Talmud.VesselLane
