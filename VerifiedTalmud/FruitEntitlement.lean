import VerifiedTalmud.Catalog

namespace Talmud.FruitEntitlement
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:4:4.
MODELING: Compare Jeremiah’s usufruct-only position with Yose the Sidonian’s extension to finds and earnings. Test claims containing at least one listed asset. Leave dissolution of vows out of this financial comparison. -/

def covers (p : Person) (fruit : Nat) (finds : Nat) (earnings : Nat) :=
 (p=«rabbi-yirmeyah» ∧ (0<fruit ∧ finds+earnings=0)) ∨ (p=«rebbi-yose-the-sidonian» ∧ (0<fruit+finds+earnings))

theorem contrast (fruit : Nat) (finds : Nat) (earnings : Nat) : covers «rebbi-yose-the-sidonian» fruit finds earnings ∧ ¬covers «rabbi-yirmeyah» fruit finds earnings ↔ 0<finds ∨ 0<earnings := by
  have ne : «rabbi-yirmeyah» ≠ «rebbi-yose-the-sidonian» := by decide
  unfold covers; grind

theorem intersection (fruit : Nat) (finds : Nat) (earnings : Nat) : covers «rabbi-yirmeyah» fruit finds earnings ∧ covers «rebbi-yose-the-sidonian» fruit finds earnings ↔ 0<fruit ∧ finds=0 ∧ earnings=0 := by
  have ne : «rabbi-yirmeyah» ≠ «rebbi-yose-the-sidonian» := by decide
  unfold covers; grind

end Talmud.FruitEntitlement
