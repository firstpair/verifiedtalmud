import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryGifts
open Catalog

/- SOURCE: Chullin 130a:1–3.
MODELING: The cited grant to Aaron and his sons limits sacrificial dues to those stated. Contrast the proposed a fortiori addition of ordinary gifts with that limitation. -/

def ordinaryGifts (p : Person) (ordinary : Prop) (dedicated : Prop) (transfer : Prop) := p=«aaron» ∧ (ordinary ∨ (dedicated ∧ transfer))

theorem criterion (ordinary : Prop) (dedicated : Prop) : ordinaryGifts «aaron» ordinary dedicated True ∧ ¬ordinaryGifts «aaron» ordinary dedicated False ↔ dedicated ∧ ¬ordinary := by
  unfold ordinaryGifts at *
  grind

theorem consequence (ordinary : Prop) (dedicated : Prop) : ¬ordinaryGifts «aaron» ordinary dedicated True ∧ ¬ordinaryGifts «aaron» ordinary dedicated False ↔ ¬ordinary ∧ ¬dedicated := by
  unfold ordinaryGifts at *
  grind

end Talmud.OrdinaryGifts
