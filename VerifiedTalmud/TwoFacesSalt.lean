import VerifiedTalmud.Catalog

namespace Talmud.TwoFacesSalt
open Catalog

/- SOURCE: Menachot 21a:18–19.
MODELING: Abaye transfers the described sequence to the cooking context. Track distinct ordered events, not quantities of salt. -/

def sequence (p : Person) (first : Nat) (turn : Nat) (last : Nat) := p=abaye ∧ first<turn ∧ turn<last

theorem minimumSpan (first : Nat) (turn : Nat) (last : Nat) : sequence abaye first turn last → first+2≤last := by
  unfold sequence at *
  grind

theorem uniqueInterveningTurn (first : Nat) (turn : Nat) (last : Nat) : sequence abaye first turn last → last=first+2 → turn=first+1 := by
  unfold sequence at *
  grind

end Talmud.TwoFacesSalt
