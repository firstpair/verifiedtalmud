import VerifiedTalmud.Catalog

namespace Talmud.WaferSurplus
open Catalog
set_option autoImplicit false

def priests (p : Person) (h u c : Nat) := p=«shimon-bar-yochai» ∧ u+c=h

theorem compare (h u c : Nat) (x : priests «shimon-bar-yochai» h u c) : 2*h-u=h+c ∧ (h+c=h ↔ u=h) := by
  unfold priests at *
  grind

theorem vary (h u c v d : Nat) (x : priests «shimon-bar-yochai» h u c) (y : priests «shimon-bar-yochai» h v d) : (u<v ↔ d<c) ∧ v-u=c-d := by
  unfold priests at *
  grind

end Talmud.WaferSurplus
