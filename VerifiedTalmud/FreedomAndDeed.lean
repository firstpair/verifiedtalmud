import VerifiedTalmud.Catalog

namespace Talmud.FreedomAndDeed
open Catalog

/- SOURCE: Gittin 39a:14.
MODELING: Ulla reports Rabbi Yohanan's two consequences of renunciation. Deed denotes a continuing requirement, not possession of a document. -/

def report (p : Person) (renounces : Prop) (free : Prop) (deed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (renounces → free ∧ deed)

def substitute (free : Prop) (deed : Prop) := free → ¬deed

theorem noSubstitution (renounces : Prop) (free : Prop) (deed : Prop) : report «rabbi-yochanan-b-napacha» renounces free deed → substitute free deed → ¬renounces := by
  unfold report substitute at *
  grind

theorem independentInference (renounces : Prop) (free : Prop) (deed : Prop) : report «rabbi-yochanan-b-napacha» renounces free deed → ¬deed → free → ¬renounces ∧ substitute free deed := by
  unfold report substitute at *
  grind

end Talmud.FreedomAndDeed
