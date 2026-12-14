import VerifiedTalmud.Catalog

namespace Talmud.StovePermissionSplit
open Catalog
set_option autoImplicit false

def support (p : Person) (c k s r : Prop) := p=«rava» ∧ ((c → s) ∧ (r → k))

theorem counter (c k s r : Prop) (x : support «rava» c k s r) (h : c ∧ ¬k) : s ∧ ¬r := by
  unfold support at *
  grind

theorem forced (c k : Prop) : (¬(support «rava» c k False False) ∧ ¬(support «rava» c k True True)) ↔ c ∧ ¬k := by
  unfold support at *
  grind

end Talmud.StovePermissionSplit
