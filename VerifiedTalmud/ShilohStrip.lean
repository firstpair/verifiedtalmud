import VerifiedTalmud.Catalog

namespace Talmud.ShilohStrip
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (b j s t : Prop) := p=«rabi» ∧ (b ∧ j ∧ (b ∧ j → s) ∧ (s → t))

theorem proximity (b j s t : Prop) (x : reconcile «rabi» b j s t) : s ∧ t ∧ ¬(j → ¬b) := by
  unfold reconcile at *
  grind

theorem limits (b j : Prop) : (reconcile «rabi» b j True True ↔ b ∧ j) ∧ ¬reconcile «rabi» b j True False := by
  unfold reconcile at *
  grind

end Talmud.ShilohStrip
