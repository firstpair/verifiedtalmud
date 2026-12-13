import VerifiedTalmud.Catalog

namespace Talmud.PalmAndBlemish
open Catalog

/- SOURCE: Temurah 7a:13–16.
MODELING: Model the alternative version's within-kind comparison and Rava's extension to designation for value. Indirect marks the lowered apparent purpose, not a denial that designation occurred. -/

def basis (p : Person) (hasFitKind : Prop) (disparages : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (disparages ↔ hasFitKind)

def extension (p : Person) (disparages : Prop) (liable : Prop) := p=rava ∧ (disparages → liable)

theorem extensionToIndirectUse (hasFitKind : Prop) (disparages : Prop) (liable : Prop) (indirect : Prop) : basis «rabbi-yochanan-b-napacha» hasFitKind disparages → extension rava disparages liable → indirect → hasFitKind → liable ∧ ¬(indirect → ¬liable) := by
  unfold basis extension at *
  grind

theorem noAutomaticConverse (hasFitKind : Prop) (disparages : Prop) : basis «rabbi-yochanan-b-napacha» hasFitKind disparages → ¬hasFitKind → ¬disparages ∧ extension rava disparages True ∧ extension rava disparages False := by
  unfold basis extension at *
  grind

end Talmud.PalmAndBlemish
