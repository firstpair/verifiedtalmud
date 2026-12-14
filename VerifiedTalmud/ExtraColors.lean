import VerifiedTalmud.Catalog

namespace Talmud.ExtraColors
open Catalog

/- SOURCE: Niddah 21b:5–7.
MODELING: Formalize the argument about green and white. An added example must either inform the Rabbis’ treatment or express Yehuda’s disagreement. Assume the easier inference makes the first explanation redundant. -/

def account (p : Person) (disputed : Prop) (informative : Prop) (needed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (needed → informative ∨ disputed)

theorem inference (disputed : Prop) (informative : Prop) (needed : Prop) : account «rabbi-yehudah-b-ilai» disputed informative needed → needed → ¬informative → disputed := by
  unfold account at *
  grind

theorem limitOfRedundancy (disputed : Prop) (informative : Prop) (needed : Prop) : ¬disputed → (account «rabbi-yehudah-b-ilai» disputed informative needed ↔ ¬needed ∨ informative) := by
  unfold account at *
  grind

end Talmud.ExtraColors
