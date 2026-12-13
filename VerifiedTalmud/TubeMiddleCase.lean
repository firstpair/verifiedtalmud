import VerifiedTalmud.Catalog

namespace Talmud.TubeMiddleCase
open Catalog

/- SOURCE: Shabbat 146b:5–6.
MODELING: Resolve the parenthesized negation using the discussion in paragraph six. Compare first insertion with replacement for a previously cut tube. -/

def restore (cut : Prop) (inserted : Prop) := cut ∧ inserted

def lenient (p : Person) (cut : Prop) := p=«rabbi-yoshiah» ∧ cut

theorem middleCase (cut : Prop) (inserted : Prop) : lenient «rabbi-yoshiah» cut ∧ ¬restore cut inserted ↔ cut ∧ ¬inserted := by
  unfold restore lenient at *
  grind

theorem endpointAgreement (cut : Prop) (inserted : Prop) : (cut ↔ inserted) → (lenient «rabbi-yoshiah» cut ↔ restore cut inserted) := by
  unfold restore lenient at *
  grind

end Talmud.TubeMiddleCase
