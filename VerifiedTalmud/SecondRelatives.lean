import VerifiedTalmud.Catalog

namespace Talmud.SecondRelatives
open Catalog

/- SOURCE: Yevamot 51a:8–9.
MODELING: For two successive documents let first mark the first recipient's relatives. Compare restrictions on one group at a time, holding other grounds fixed. -/

def single (p : Person) (first : Prop) (barred : Prop) := p=«rabban-gamliel» ∧ (barred ↔ first)

def both (barred : Prop) := barred

theorem correlation (first : Prop) (barred : Prop) : (single «rabban-gamliel» first barred ↔ both barred) ↔ first := by
  unfold single both at *
  grind

theorem oppositeApplications (first : Prop) (barred : Prop) : single «rabban-gamliel» first barred → ∀ b : Prop, single «rabban-gamliel» (¬first) b → ¬(b ↔ barred) := by
  unfold single at *
  grind

end Talmud.SecondRelatives
