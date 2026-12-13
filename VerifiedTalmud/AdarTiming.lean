import VerifiedTalmud.Catalog

namespace Talmud.AdarTiming
open Catalog
set_option autoImplicit false

def calendar (p : Person) (i v n : Prop) := p=«shimon-bar-yochai» ∧ ((i → v) ∧ n)

theorem distinguish (i v n : Prop) (x : calendar «shimon-bar-yochai» i v n) (h : i) : v ∧ n ∧ ¬(v → ¬n) := by
  unfold calendar at *
  grind

theorem independence (i n : Prop) : (calendar «shimon-bar-yochai» i True n ∧ calendar «shimon-bar-yochai» i False n) ↔ n ∧ ¬i := by
  unfold calendar at *
  grind

end Talmud.AdarTiming
