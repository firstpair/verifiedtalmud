import VerifiedTalmud.Catalog

namespace Talmud.SuccessorStatus
open Catalog
set_option autoImplicit false

def chain (p : Person) (m r t : Prop) := p=«rabbi-chiyya» ∧ ((m → r) ∧ (r → t))

theorem successor (m r t : Prop) (x : chain «rabbi-chiyya» m r t) (a : m) : t ∧ ¬(m → ¬t) := by
  unfold chain at *
  grind

theorem gap (m t : Prop) : (chain «rabbi-chiyya» m True t ∨ chain «rabbi-chiyya» m False t) ↔ (m → t) := by
  unfold chain at *
  grind

end Talmud.SuccessorStatus
