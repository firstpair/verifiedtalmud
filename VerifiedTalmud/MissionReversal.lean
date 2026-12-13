import VerifiedTalmud.Catalog

namespace Talmud.MissionReversal
open Catalog
set_option autoImplicit false

def choice (p : Person) (d s e : Prop) := p=«rabban-yochanan-b-zakkai» ∧ ((d → ¬s) ∧ (e → s))

theorem joint (d s e : Prop) (h : choice «rabban-yochanan-b-zakkai» d s e) (a : e) : ¬d ∧ s := by
  unfold choice at *
  grind

theorem limit (d : Prop) : (choice «rabban-yochanan-b-zakkai» d True False ∧ choice «rabban-yochanan-b-zakkai» d True True) ↔ ¬d := by
  unfold choice at *
  grind

end Talmud.MissionReversal
