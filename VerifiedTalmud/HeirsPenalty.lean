import VerifiedTalmud.Catalog

namespace Talmud.HeirsPenalty
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:11.
MODELING: Flags denote collection rights in the ketubah under discussion. Yose ben Jacob reads the repetition as excluding the narrower personal disability. -/

def personal (woman : Prop) := ¬woman

def extended (p : Person) (woman : Prop) (heirs : Prop) := p=«rebbi-yose-b-jacob» ∧ ¬woman ∧ ¬heirs

theorem newExclusion (woman : Prop) (heirs : Prop) : personal woman ∧ ¬extended «rebbi-yose-b-jacob» woman heirs ↔ ¬woman ∧ heirs := by
  unfold personal extended at *
  grind

theorem transmissionCondition (woman : Prop) (heirs : Prop) : (heirs → woman) → (personal woman ↔ extended «rebbi-yose-b-jacob» woman heirs) := by
  unfold personal extended at *
  grind

end Talmud.HeirsPenalty
