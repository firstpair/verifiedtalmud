import VerifiedTalmud.Catalog

namespace Talmud.FutureWording
open Catalog

/- SOURCE: Zevachim 11b:6–7.
MODELING: Grant the prior derivation. Test the proposed inference that a second use is available because the first alone would not need the future wording. Additional denotes Shmuel's application. -/

def contrast (p : Person) (base : Prop) (future : Prop) (additional : Prop) := p=«shmuel-(amora)» ∧ (base ∧ ¬additional → ¬future)

theorem twoUses (base : Prop) (future : Prop) (additional : Prop) : contrast «shmuel-(amora)» base future additional → base → future → additional := by
  unfold contrast at *
  grind

theorem needForBothClues (base : Prop) (future : Prop) : ¬(base ∧ future) → ∀ b : Prop, contrast «shmuel-(amora)» base future b := by
  unfold contrast at *
  grind

end Talmud.FutureWording
