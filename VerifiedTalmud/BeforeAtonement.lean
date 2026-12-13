import VerifiedTalmud.Catalog

namespace Talmud.BeforeAtonement
open Catalog

/- SOURCE: Chullin 117a:11.
MODELING: Yohanan transfers absence of misuse liability from after atonement to before it. Separate the after-status premise from the equality premise. -/

def beforeAtonement (p : Person) (before : Prop) (after : Prop) (same : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((same → (before ↔ after)) ∧ ¬after)

theorem criterion (before : Prop) (after : Prop) (same : Prop) (h : beforeAtonement «rabbi-yochanan-b-napacha» before after same) (s : same) : ¬before := by
  unfold beforeAtonement at *
  grind

theorem consequence (same : Prop) : beforeAtonement «rabbi-yochanan-b-napacha» True False same ↔ ¬same := by
  unfold beforeAtonement at *
  grind

end Talmud.BeforeAtonement
