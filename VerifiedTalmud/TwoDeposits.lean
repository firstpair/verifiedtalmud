import VerifiedTalmud.Catalog

namespace Talmud.TwoDeposits
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:7:3.
MODELING: Implement Johanan’s distinction between unavoidable use of two places and a deliberate division. Treat insufficient capacity as the sole practical cause. -/

def forced (p : Person) (available : Nat) (required : Nat) (splitIntent : Prop) := p=«rabbi-yochanan-b-napacha» ∧ available<required ∧ ¬splitIntent

theorem lastUnit (available : Nat) (required : Nat) (splitIntent : Prop) : forced «rabbi-yochanan-b-napacha» available required splitIntent ∧ ¬forced «rabbi-yochanan-b-napacha» (available+1) required splitIntent ↔ required=available+1 ∧ ¬splitIntent := by
  unfold forced at *
  grind

theorem noDivision (available : Nat) (required : Nat) (splitIntent : Prop) : ¬splitIntent → (¬forced «rabbi-yochanan-b-napacha» available required splitIntent ↔ required≤available) := by
  unfold forced at *
  grind

end Talmud.TwoDeposits
