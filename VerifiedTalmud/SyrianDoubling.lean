import VerifiedTalmud.Catalog

namespace Talmud.SyrianDoubling
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:4:4.
MODELING: Model Haggai’s objection to repeating the Syrian challah arrangement for teruma. Followup denotes the further tithe obligation. -/

def objection (p : Person) (second : Prop) (followup : Prop) (untithed : Prop) := p=«rabbi-haggai» ∧ (second ∧ followup → untithed)

theorem compatibilityBound (second : Prop) (followup : Prop) (untithed : Prop) : objection «rabbi-haggai» second followup untithed → ¬untithed → ¬second ∨ ¬followup := by
  unfold objection at *
  grind

theorem analogyFailure (second : Prop) (untithed : Prop) : second → ¬untithed → objection «rabbi-haggai» second False untithed ∧ ¬objection «rabbi-haggai» second True untithed := by
  unfold objection at *
  grind

end Talmud.SyrianDoubling
