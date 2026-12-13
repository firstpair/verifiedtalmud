import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryOpening
open Catalog

/- SOURCE: Zevachim 55b:4.
MODELING: Yose bar Hanina’s open-door requirement as a necessary timing test in one continuous opening. Closing is the first closed instant. -/

def available (p : Person) (event : Nat) (opening : Nat) (closing : Nat) := p=«rabbi-yose-b-chanina» ∧ opening≤event ∧ event<closing

theorem remainingInterval (event : Nat) (opening : Nat) (closing : Nat) (delay : Nat) : available «rabbi-yose-b-chanina» event opening closing → (available «rabbi-yose-b-chanina» (event+delay) opening closing ↔ delay<closing-event) := by
  unfold available at *
  grind

theorem firstAdmissibleInstant (event : Nat) (opening : Nat) (closing : Nat) (delay : Nat) : event<opening → opening<closing → available «rabbi-yose-b-chanina» (event+(opening-event)) opening closing ∧ (available «rabbi-yose-b-chanina» (event+delay) opening closing → opening-event≤delay) := by
  unfold available at *
  grind

end Talmud.SanctuaryOpening
