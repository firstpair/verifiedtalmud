import VerifiedTalmud.Catalog

namespace Talmud.ImmediatePossession
open Catalog

/- SOURCE: Bava Batra 41a:7–8.
MODELING: Nahman refuses to follow the immediate presumption reported for Judah and Ishmael. Test the earlier rule only in cases lacking an independent ground of title. -/

def immediatePossession (p : Person) (present : Prop) (use : Prop) (other : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (present ∧ use ∧ ¬other)

theorem criterion (present : Prop) (use : Prop) (other : Prop) (h : present ∧ use) : immediatePossession «rabbi-yehudah-b-ilai» present use other ↔ ¬other := by
  unfold immediatePossession at *
  grind

theorem consequence (use : Prop) (other : Prop) : immediatePossession «rabbi-yehudah-b-ilai» True use other ∧ ¬immediatePossession «rabbi-yehudah-b-ilai» False use other ↔ use ∧ ¬other := by
  unfold immediatePossession at *
  grind

end Talmud.ImmediatePossession
