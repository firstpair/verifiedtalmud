import VerifiedTalmud.Catalog

namespace Talmud.RoadsideSpan
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:5:2.
MODELING: Consider the two-thousand-cubit allowances on opposite rays under the reports of Johanan ben Nuri and Judah. Do not resolve whether the sleeper formally acquires residence. -/

def first (p : Person) (east : Nat) (west : Nat) := p=«rabbi-yohanan-b-nuri» ∧ east≤2000 ∧ west≤2000

def second (p : Person) (east : Nat) (west : Nat) := p=«rabbi-yehudah-b-ilai» ∧ east≤2000 ∧ west≤2000

theorem diameter (east : Nat) (west : Nat) : first «rabbi-yohanan-b-nuri» east west ∨ second «rabbi-yehudah-b-ilai» east west → (east+west=4000 ↔ east=2000 ∧ west=2000) := by
  unfold first second at *
  grind

theorem asymmetry (east : Nat) (west : Nat) : first «rabbi-yohanan-b-nuri» east west → east+west=3999 → (east=2000 ∧ west=1999) ∨ (west=2000 ∧ east=1999) := by
  unfold first at *
  grind

end Talmud.RoadsideSpan
