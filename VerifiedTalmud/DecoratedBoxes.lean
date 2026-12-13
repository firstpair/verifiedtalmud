import VerifiedTalmud.Catalog

namespace Talmud.DecoratedBoxes
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:4:6.
MODELING: In the decoration case hold shown quantity at or above normal. Hebrew hadas is myrtle. Compare full exclusion with exclusion of the increment alone. -/

def allShown (p : Person) (shown : Nat) (barred : Nat) := p=«rabbi-yochanan-b-napacha» ∧ barred=shown

def extra (p : Person) (usual : Nat) (shown : Nat) (barred : Nat) := p=«rabbi-shimon-b-lakish» ∧ barred=shown-usual

theorem retainedStock (usual : Nat) (shown : Nat) (barred : Nat) : usual≤shown → extra «rabbi-shimon-b-lakish» usual shown barred → shown-barred=usual := by
  unfold extra at *
  grind

theorem agreementBoundary (usual : Nat) (shown : Nat) (barred : Nat) : usual≤shown → (allShown «rabbi-yochanan-b-napacha» shown barred ∧ extra «rabbi-shimon-b-lakish» usual shown barred ↔ usual=0 ∧ barred=shown) := by
  unfold allShown extra at *
  grind

end Talmud.DecoratedBoxes
