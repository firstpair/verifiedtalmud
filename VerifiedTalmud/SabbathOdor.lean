import VerifiedTalmud.Catalog

namespace Talmud.SabbathOdor
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:2:3.
MODELING: Limit the comparison in the explanation of Ishmael's rule to pitch and fish innards. Use odor while burning for the distinguishing objection, without inferring general fitness. -/

def odor (burning : Prop) (pitch : Prop) := pitch ∨ ¬burning

def screen (p : Person) (pitch : Prop) := p=«rabbi-yishmael-b-elisha» ∧ pitch

theorem discrimination (burning : Prop) : ¬(odor burning True ↔ odor burning False) ↔ burning := by
  unfold odor at *
  grind

theorem falsePositives (burning : Prop) (pitch : Prop) : odor burning pitch ∧ ¬screen «rabbi-yishmael-b-elisha» pitch ↔ ¬burning ∧ ¬pitch := by
  unfold odor screen at *
  grind

end Talmud.SabbathOdor
