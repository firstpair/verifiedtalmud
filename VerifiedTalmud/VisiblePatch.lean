import VerifiedTalmud.Catalog

namespace Talmud.VisiblePatch
open Catalog
set_option autoImplicit false

def notice (p : Person) (c t : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (c ∨ t)

theorem inspect (c t : Prop) : ¬(notice «rabban-shimon-b-gamliel-(ii)» c t ↔ notice «rabban-shimon-b-gamliel-(ii)» c (¬t)) ↔ ¬c := by
  unfold notice at *
  grind

theorem hidden (c t : Prop) (x : ¬notice «rabban-shimon-b-gamliel-(ii)» c t) : ¬c ∧ notice «rabban-shimon-b-gamliel-(ii)» c True := by
  unfold notice at *
  grind

end Talmud.VisiblePatch
