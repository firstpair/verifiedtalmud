import VerifiedTalmud.Catalog

namespace Talmud.CrownSpace
open Catalog

/- SOURCE: Avodah Zarah 44a:16.
MODELING: Samuel bar Isaac invokes capacity for two tefillin. Test that reply with additive footprints. Space for two is sufficient if the crown occupies no more than one. -/

def room (p : Person) (available : Nat) (tefillin : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ 2*tefillin≤available

theorem fitCondition (available : Nat) (tefillin : Nat) (crown : Nat) : room «rabbi-shmuel-b-yitzhak» available tefillin → crown≤tefillin → tefillin+crown≤available := by
  unfold room at *
  grind

theorem tightCapacity (tefillin : Nat) (crown : Nat) : room «rabbi-shmuel-b-yitzhak» (2*tefillin) tefillin → (tefillin+crown≤2*tefillin ↔ crown≤tefillin) := by
  unfold room at *
  grind

end Talmud.CrownSpace
