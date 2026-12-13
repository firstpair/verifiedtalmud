import VerifiedTalmud.Catalog

namespace Talmud.DifferentSacredKinds
open Catalog

/- SOURCE: Zevachim 3b:4–5.
MODELING: Test the a fortiori extension from sacred to ordinary against Elazar's textual explanation of Rav. Variables denote efficacy in profaning the sacred item. -/

def textRule (p : Person) (sacred : Prop) (ordinary : Prop) := p=rav ∧ sacred ∧ ¬ordinary

def extension (sacred : Prop) (ordinary : Prop) := sacred → ordinary

theorem textBlocksTheTransfer (sacred : Prop) (ordinary : Prop) : textRule rav sacred ordinary ↔ ¬extension sacred ordinary := by
  unfold textRule extension at *
  grind

theorem directionOfInference (sacred : Prop) (ordinary : Prop) : textRule rav sacred ordinary → (ordinary → sacred) ∧ ¬(sacred ↔ ordinary) := by
  unfold textRule at *
  grind

end Talmud.DifferentSacredKinds
