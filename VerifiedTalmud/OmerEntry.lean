import VerifiedTalmud.Catalog

namespace Talmud.OmerEntry
open Catalog
set_option autoImplicit false

def source (p : Person) (e l d : Prop) := p=«rabbi-yose-b-yehudah» ∧ e ∧ (l ∨ d)

theorem timing (e l d : Prop) (h : source «rabbi-yose-b-yehudah» e l d) (a : ¬l) : e ∧ d ∧ ¬source «rabbi-yose-b-yehudah» False l d := by
  unfold source at *
  grind

theorem outside (e d : Prop) : source «rabbi-yose-b-yehudah» e True d ∧ ¬source «rabbi-yose-b-yehudah» e False d ↔ e ∧ ¬d := by
  unfold source at *
  grind

end Talmud.OmerEntry
