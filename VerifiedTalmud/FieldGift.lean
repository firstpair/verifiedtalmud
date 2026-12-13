import VerifiedTalmud.Catalog

namespace Talmud.FieldGift
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 2:1:2.
MODELING: Isolate Meir’s gift distinction from independent causes of tithe liability. The alternative comparison counts gifts as sales for this test. -/

def meir (p : Person) (sold : Prop) (otherCause : Prop) := p=«rabbi-meir» ∧ (sold ∨ otherCause)

def alternative (gift : Prop) (sold : Prop) (otherCause : Prop) := sold ∨ gift ∨ otherCause

theorem diagnosticTransfer (gift : Prop) (sold : Prop) (otherCause : Prop) : alternative gift sold otherCause ∧ ¬meir «rabbi-meir» sold otherCause ↔ gift ∧ ¬sold ∧ ¬otherCause := by
  unfold meir alternative at *
  grind

theorem practiceLimitation (gift : Prop) (sold : Prop) (otherCause : Prop) : gift → ¬meir «rabbi-meir» sold otherCause → ¬sold ∧ ¬otherCause ∧ alternative gift sold otherCause := by
  unfold meir alternative at *
  grind

end Talmud.FieldGift
