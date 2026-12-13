import VerifiedTalmud.Catalog

namespace Talmud.RepeatedShekalim
open Catalog

/- SOURCE: Megillah 30a:1–4.
MODELING: Model Abaye's six readers covering the weekly and special portions and the last reader repeating the special portion. Count textual units, with disjoint weekly and special parts. -/

def schedule (p : Person) (weekly : Nat) (special : Nat) (distinctLines : Nat) (readLines : Nat) := p=abaye ∧ 0<special ∧ distinctLines=weekly+special ∧ readLines=weekly+2*special

theorem detectableRepetition (weekly : Nat) (special : Nat) (distinctLines : Nat) (readLines : Nat) : schedule abaye weekly special distinctLines readLines → distinctLines<readLines ∧ readLines-distinctLines=special := by
  unfold schedule at *
  grind

theorem recoveringWeeklyLength (weekly : Nat) (special : Nat) (distinctLines : Nat) (readLines : Nat) : schedule abaye weekly special distinctLines readLines → 2*distinctLines-readLines=weekly := by
  unfold schedule at *
  grind

end Talmud.RepeatedShekalim
