import VerifiedTalmud.Catalog

namespace Talmud.ThresholdReclining
open Catalog
set_option autoImplicit false

def objection (w t e c : Prop) := ((t → ¬w) ∧ (c → w ∧ e))

theorem answer (w t e c : Prop) (h : objection w t e c) (k : t) : ¬w ∧ ¬c := by
  unfold objection at *
  grind

theorem neutral (e : Prop) : objection False True e False ∧ ¬objection False True e True := by
  unfold objection at *
  grind

end Talmud.ThresholdReclining
