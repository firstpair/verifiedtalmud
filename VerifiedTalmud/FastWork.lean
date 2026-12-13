import VerifiedTalmud.Catalog

namespace Talmud.FastWork
open Catalog
set_option autoImplicit false

def practice (p : Person) (c s : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (c ∧ ¬s)

theorem contrast (c s : Prop) (h : practice «rabban-shimon-b-gamliel-(ii)» c s) : ¬practice «rabban-shimon-b-gamliel-(ii)» (¬c) s ∧ ¬practice «rabban-shimon-b-gamliel-(ii)» c (¬s) := by
  unfold practice at *
  grind

theorem equal (c s : Prop) : ¬practice «rabban-shimon-b-gamliel-(ii)» c s ↔ (c → s) := by
  unfold practice at *
  grind

end Talmud.FastWork
