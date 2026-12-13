import VerifiedTalmud.Catalog

namespace Talmud.EnemyExile
open Catalog
set_option autoImplicit false

def enemy (p : Person) (d i e : Prop) := p=«shimon-bar-yochai» ∧ ((d ↔ ¬i) ∧ (i ↔ e))

theorem evidence (d i e : Prop) (x : enemy «shimon-bar-yochai» d i e) : (e ↔ ¬d) ∧ ¬(d ∧ e) := by
  unfold enemy at *
  grind

theorem reclassification (d i e : Prop) (x : enemy «shimon-bar-yochai» d i e) : enemy «shimon-bar-yochai» i d (¬e) ∧ ¬enemy «shimon-bar-yochai» i d e := by
  unfold enemy at *
  grind

end Talmud.EnemyExile
