import VerifiedTalmud.Catalog

namespace Talmud.PreparedRod
open Catalog
set_option autoImplicit false

def extra (p : Person) (a t h : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ a ∧ ¬(t ∧ h)

theorem gap (a t h : Prop) : extra «rabban-shimon-b-gamliel-(ii)» a t h ↔ a ∧ (¬t ∨ ¬h) := by
  unfold extra at *
  grind

theorem both (a t h : Prop) (x : extra «rabban-shimon-b-gamliel-(ii)» a t h) (y : t ∨ h) : a ∧ (t ↔ ¬h) := by
  unfold extra at *
  grind

end Talmud.PreparedRod
