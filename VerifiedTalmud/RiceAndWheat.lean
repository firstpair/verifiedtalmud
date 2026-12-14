import VerifiedTalmud.Catalog

namespace Talmud.RiceAndWheat
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:1:6.
MODELING: Treat rice as drawn with wheat under the narrower reading reported by Ila. Compare necessary conditions only, assuming no sufficient condition for dough obligation. -/

def restricted (p : Person) (wheat : Prop) (drawn : Prop) := p=«rabbi-shimon-b-lakish» ∧ (drawn → wheat)

def general (wheat : Prop) (barley : Prop) (drawn : Prop) := drawn → wheat ∨ barley

theorem implication (wheat : Prop) (barley : Prop) (drawn : Prop) : restricted «rabbi-shimon-b-lakish» wheat drawn → general wheat barley drawn := by
  unfold restricted general at *
  grind

theorem barleyTest (wheat : Prop) (barley : Prop) (drawn : Prop) : general wheat barley drawn ∧ ¬restricted «rabbi-shimon-b-lakish» wheat drawn ↔ drawn ∧ barley ∧ ¬wheat := by
  unfold restricted general at *
  grind

end Talmud.RiceAndWheat
