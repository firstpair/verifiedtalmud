import VerifiedTalmud.Catalog

namespace Talmud.SinaiSchedule
open Catalog
set_option autoImplicit false

def busy (p : Person) (t s : Prop) := p=«rabbi-yose-b-chalafta» ∧ t ∨ s

theorem weak (s : Prop) : busy «rabbi-yose-b-chalafta» False s ∧ busy «rabbi-yose-b-chalafta» True s ↔ s := by
  unfold busy at *
  grind

theorem exclude (t s : Prop) (h : busy «rabbi-yose-b-chalafta» t s) (a : ¬s) : t ∧ ¬busy «rabbi-yose-b-chalafta» False s := by
  unfold busy at *
  grind

end Talmud.SinaiSchedule
