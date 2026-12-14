import VerifiedTalmud.Catalog

namespace Talmud.DawnAndAshes
open Catalog

/- SOURCE: Zevachim 20a:13.
MODELING: Treat first work as the beginning of the relevant service and washing for ashes as effective at or before this beginning. Compare the stated case with an unconditional dawn reset. -/

def credited (p : Person) (wash : Nat) (dawn : Nat) (firstWork : Nat) := p=«rabbi-yochanan-b-napacha» ∧ wash≤firstWork ∧ firstWork<dawn

def reset (wash : Nat) (dawn : Nat) := wash<dawn

theorem morningDistinction (wash : Nat) (dawn : Nat) (firstWork : Nat) : credited «rabbi-yochanan-b-napacha» wash dawn firstWork → reset wash dawn := by
  unfold credited reset at *
  grind

theorem latestPossibleStart (wash : Nat) (dawn : Nat) : (∃ w : Nat, credited «rabbi-yochanan-b-napacha» wash dawn w) ↔ wash<dawn := by
  unfold credited
  constructor
  · grind
  · intro h; exact ⟨wash, by grind⟩

end Talmud.DawnAndAshes
