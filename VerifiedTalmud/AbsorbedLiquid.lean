import VerifiedTalmud.Catalog

namespace Talmud.AbsorbedLiquid
open Catalog

/- SOURCE: Niddah 62b:13–15.
MODELING: Use Pappa's distinction between ability to emerge and concern of the owner. Leave the fourth combination outside the described cases. -/

def domain (emerges : Prop) (particular : Prop) := emerges ∨ ¬particular

def lakish (p : Person) (emerges : Prop) := p=«rabbi-shimon-b-lakish» ∧ emerges

def yohanan (p : Person) (emerges : Prop) (particular : Prop) := p=«rabbi-yochanan-b-napacha» ∧ emerges ∧ particular

theorem disputedQuadrant (emerges : Prop) (particular : Prop) : domain emerges particular → (¬(lakish «rabbi-shimon-b-lakish» emerges ↔ yohanan «rabbi-yochanan-b-napacha» emerges particular) ↔ emerges ∧ ¬particular) := by
  unfold domain lakish yohanan at *
  grind

theorem sharedPositiveCase (emerges : Prop) (particular : Prop) : lakish «rabbi-shimon-b-lakish» emerges ∧ yohanan «rabbi-yochanan-b-napacha» emerges particular ↔ emerges ∧ particular := by
  unfold lakish yohanan at *
  grind

end Talmud.AbsorbedLiquid
