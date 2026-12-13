import VerifiedTalmud.Catalog

namespace Talmud.WeeklyRecurrence
open Catalog

/- SOURCE: Ketubot 62b:5.
MODELING: Samuel’s recurring Sabbath-eve interval in days. Compare successive weekly dates without attributing the alternative verse gloss to a particular transmitter. -/

def nextDate (p : Person) (first : Nat) (second : Nat) := p=«shmuel-(amora)» ∧ second=first+7

theorem twoIntervals (first : Nat) (second : Nat) (third : Nat) : nextDate «shmuel-(amora)» first second → nextDate «shmuel-(amora)» second third → third=first+14 := by
  unfold nextDate at *
  grind

theorem recoverIntermediate (first : Nat) (second : Nat) (third : Nat) : nextDate «shmuel-(amora)» first second → nextDate «shmuel-(amora)» second third → 2*second=first+third := by
  unfold nextDate at *
  grind

end Talmud.WeeklyRecurrence
