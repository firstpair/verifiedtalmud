import VerifiedTalmud.Catalog

namespace Talmud.DistinctiveSigns
open Catalog

/- SOURCE: Yevamot 120b:2–5.
MODELING: In the proposed defense of Rava, ordinary signs fail distinctiveness and loanable objects fail reliability. Treat both as independent objections for movable items. -/

def distinctiveSigns (p : Person) (distinctive : Prop) (loanable : Prop) := p=rava ∧ (distinctive ∧ ¬loanable)

theorem criterion (distinctive : Prop) : distinctiveSigns rava distinctive False ∧ ¬distinctiveSigns rava distinctive True ↔ distinctive := by
  unfold distinctiveSigns at *
  grind

theorem consequence (distinctive : Prop) (loanable : Prop) : ¬distinctiveSigns rava distinctive loanable ↔ ¬distinctive ∨ loanable := by
  unfold distinctiveSigns at *
  grind

end Talmud.DistinctiveSigns
