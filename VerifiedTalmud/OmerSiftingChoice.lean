import VerifiedTalmud.Catalog

namespace Talmud.OmerSiftingChoice
open Catalog

/- SOURCE: Menachot 63b:12–13.
MODELING: Rava explains the choice of five seah on weekdays and three on Sabbaths by the tradeoff with sifting. Aggregate repeated cases without assigning a price to labor. -/

def schedule (p : Person) (weekdays : Nat) (sabbaths : Nat) (volume : Nat) := p=rava ∧ volume=5*weekdays+3*sabbaths

theorem savedVolume (weekdays : Nat) (sabbaths : Nat) (volume : Nat) : schedule rava weekdays sabbaths volume → volume+2*sabbaths=5*(weekdays+sabbaths) := by
  unfold schedule at *
  grind

theorem mixThreshold (weekdays : Nat) (sabbaths : Nat) (volume : Nat) : schedule rava weekdays sabbaths volume → (4*(weekdays+sabbaths)<volume ↔ sabbaths<weekdays) := by
  unfold schedule at *
  grind

end Talmud.OmerSiftingChoice
