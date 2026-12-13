import VerifiedTalmud.Catalog

namespace Talmud.DigestionDurationVersions
open Catalog

/- SOURCE: Berakhot 53b:21–23.
MODELING: Follow the English allocation of Lakish's two reports. Test a strict elapsed-time bound for the larger meal and thirst from eating for the smaller. Johanan's hunger criterion is separate. -/

def hunger (p : Person) (hungry : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬hungry

def measure (p : Person) (elapsed : Nat) (fourMil : Nat) (thirsty : Prop) (large : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((large ∧ elapsed<fourMil) ∨ (¬large ∧ thirsty))

theorem largerMealContrast (elapsed : Nat) (fourMil : Nat) (hungry : Prop) (thirsty : Prop) (large : Prop) : large → ¬hungry → (hunger «rabbi-yochanan-b-napacha» hungry ∧ ¬measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty large ↔ fourMil≤elapsed) := by
  unfold hunger measure at *
  grind

theorem whenMealSizeMatters (elapsed : Nat) (fourMil : Nat) (thirsty : Prop) : ¬(measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty True ↔ measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty False) ↔ ¬(thirsty ↔ elapsed<fourMil) := by
  unfold measure at *
  grind

end Talmud.DigestionDurationVersions
