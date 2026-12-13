import VerifiedTalmud.Catalog

namespace Talmud.PotPerforation
open Catalog
set_option autoImplicit false

def exempt (p : Person) (h r : Prop) := p=«shimon-bar-yochai» ∧ (h → r)

theorem contrast (h : Prop) : (exempt «shimon-bar-yochai» h True ∧ ¬exempt «shimon-bar-yochai» h False) ↔ h := by
  unfold exempt at *
  grind

theorem modify (r : Prop) : (exempt «shimon-bar-yochai» False r ∧ ¬exempt «shimon-bar-yochai» True r) ↔ ¬r := by
  unfold exempt at *
  grind

end Talmud.PotPerforation
