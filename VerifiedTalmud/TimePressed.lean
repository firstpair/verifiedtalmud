import VerifiedTalmud.Catalog

namespace Talmud.TimePressed
open Catalog
set_option autoImplicit false

def pressure (p : Person) (m t e : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((m ∧ t → e))

theorem identify (m t e : Prop) (h : pressure «rabbi-yose-b-chalafta» m t e) (a : m) (b : ¬e) : ¬t ∧ ¬pressure «rabbi-yose-b-chalafta» m True e := by
  unfold pressure at *
  grind

theorem extension (m t : Prop) : (pressure «rabbi-yose-b-chalafta» m t False ∧ ¬(m → False)) ↔ m ∧ ¬t := by
  unfold pressure at *
  grind

end Talmud.TimePressed
