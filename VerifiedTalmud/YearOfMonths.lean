import VerifiedTalmud.Catalog

namespace Talmud.YearOfMonths
open Catalog

/- SOURCE: Megillah 5a:10.
MODELING: Model Shmuel's count by complete months only. A candidate shortcut credits one additional month for a positive remainder. No fixed annual length or leap rule is assumed. -/

def months (p : Person) (required : Nat) (complete : Nat) := p=«shmuel-(amora)» ∧ required≤complete

def shortcut (required : Nat) (complete : Nat) (extraDays : Nat) := required≤complete ∨ (0<extraDays ∧ required≤complete+1)

theorem exactErrorInterval (required : Nat) (complete : Nat) (extraDays : Nat) : shortcut required complete extraDays ∧ ¬months «shmuel-(amora)» required complete ↔ required=complete+1 ∧ 0<extraDays := by
  unfold months shortcut at *
  grind

theorem twoMonthsMissing (required : Nat) (complete : Nat) (extraDays : Nat) : complete+2≤required → ¬shortcut required complete extraDays ∧ ¬months «shmuel-(amora)» required complete := by
  unfold months shortcut at *
  grind

end Talmud.YearOfMonths
