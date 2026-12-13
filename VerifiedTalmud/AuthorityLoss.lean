import VerifiedTalmud.Catalog

namespace Talmud.AuthorityLoss
open Catalog
set_option autoImplicit false

def authority (p : Person) (m e s : Prop) := p=«rabbi-yose-b-yehudah» ∧ ((s ∧ m → e))

theorem challenge (m e s : Prop) (x : authority «rabbi-yose-b-yehudah» m e s) (q : s) (h : ¬e) : ¬m := by
  unfold authority at *
  grind

theorem answer (e : Prop) : (authority «rabbi-yose-b-yehudah» True e True ∧ authority «rabbi-yose-b-yehudah» False e True) ↔ e := by
  unfold authority at *
  grind

end Talmud.AuthorityLoss
