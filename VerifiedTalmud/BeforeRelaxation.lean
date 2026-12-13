import VerifiedTalmud.Catalog

namespace Talmud.BeforeRelaxation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:9:1–2.
MODELING: Zeira transmits the dating of both rules to before the relaxation about utensils. Use relative timestamps, without claiming the earlier arrangements remained mandatory later. -/

def beforeRelaxation (p : Person) (pipes : Nat) (rods : Nat) (change : Nat) := p=«rav-zera» ∧ (pipes<change ∧ rods<change)

theorem criterion (pipes : Nat) (rods : Nat) (change : Nat) : beforeRelaxation «rav-zera» pipes rods change ↔ max pipes rods<change := by
  unfold beforeRelaxation at *
  grind

theorem consequence (pipes : Nat) (rods : Nat) (change : Nat) : beforeRelaxation «rav-zera» pipes rods (change-1) ↔ max pipes rods+2≤change := by
  unfold beforeRelaxation at *
  grind

end Talmud.BeforeRelaxation
