import VerifiedTalmud.Catalog

namespace Talmud.MealInterruptionReading
open Catalog

/- SOURCE: Berakhot 45b:16.
MODELING: For three diners in the two stated split cases, use Rava’s direction of interruption as a strict majority of those ready. Do not extrapolate to larger groups. -/

def splitCase (ready : Nat) (stillEating : Nat) := ready+stillEating=3 ∧ 0<ready ∧ 0<stillEating

def interrupt (p : Person) (ready : Nat) (stillEating : Nat) := p=rava ∧ ready>stillEating

theorem whoPauses (ready : Nat) (stillEating : Nat) : splitCase ready stillEating → (interrupt rava ready stillEating ↔ ready=2 ∧ stillEating=1) := by
  unfold splitCase interrupt at *
  grind

theorem switchingSides (ready : Nat) (stillEating : Nat) : splitCase ready stillEating → (interrupt rava stillEating ready ↔ ¬interrupt rava ready stillEating) := by
  unfold splitCase interrupt at *
  grind

end Talmud.MealInterruptionReading
