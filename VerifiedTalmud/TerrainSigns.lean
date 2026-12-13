import VerifiedTalmud.Catalog

namespace Talmud.TerrainSigns
open Catalog
set_option autoImplicit false

def eligible (p : Person) (s d m v : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (s ∧ ¬(d ∧ m) ∧ ¬(¬d ∧ v))

theorem double (s d : Prop) (h : eligible «rabban-shimon-b-gamliel-(ii)» s d True True) : False := by
  unfold eligible at *
  grind

theorem different (s m v : Prop) : (eligible «rabban-shimon-b-gamliel-(ii)» s True m v ∧ ¬eligible «rabban-shimon-b-gamliel-(ii)» s False m v) ↔ s ∧ ¬m ∧ v := by
  unfold eligible at *
  grind

end Talmud.TerrainSigns
