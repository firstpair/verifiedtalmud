import VerifiedTalmud.Catalog

namespace Talmud.RiverSusceptibility
open Catalog

/- SOURCE: Chullin 74b:20–23.
MODELING: Follow Johanan’s river objection and the alternative predicted by Lakish’s single body premise. Model only the two routes compared there. -/

def river (p : Person) (water : Prop) (ready : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (ready ↔ water)

def oneBody (p : Person) (water : Prop) (maternal : Prop) (ready : Prop) := p=«rabbi-shimon-b-lakish» ∧ (ready ↔ water ∨ maternal)

theorem divergence (water : Prop) (maternal : Prop) (ready : Prop) : ¬(river «rabbi-yochanan-b-napacha» water ready ↔ oneBody «rabbi-shimon-b-lakish» water maternal ready) ↔ maternal ∧ ¬water := by
  unfold river oneBody at *
  grind

theorem testDesign (water : Prop) (maternal : Prop) (ready : Prop) : river «rabbi-yochanan-b-napacha» water ready → oneBody «rabbi-shimon-b-lakish» water maternal ready → ready → water ∧ oneBody «rabbi-shimon-b-lakish» water False ready ∧ oneBody «rabbi-shimon-b-lakish» water True ready := by
  unfold river oneBody at *
  grind

end Talmud.RiverSusceptibility
