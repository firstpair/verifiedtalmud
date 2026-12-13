import VerifiedTalmud.Catalog

namespace Talmud.MoonRenewal
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:2:14.
MODELING: Use inclusive day indices for the two visual cutoffs. Equate completion to day fourteen only under Yose ben Abun’s comparison. Do not infer a fixed phase for half a stick. -/

def visual (p : Person) (day : Nat) (earlier : Nat) := p=«rabbi-yaakov-b-acha» ∧ day≥1 ∧ day≤earlier

def calendar (p : Person) (day : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ day≥1 ∧ day≤14

def phase (day : Nat) (full : Nat) := day≥1 ∧ day≤full

theorem endPointTest (day : Nat) (full : Nat) : 14≤full → (calendar «rebbi-yose-b-rebbu-abun» day → phase day full) ∧ (phase 15 full ↔ full>14) := by
  unfold calendar phase at *
  grind

theorem firstExtraDay (earlier : Nat) : calendar «rebbi-yose-b-rebbu-abun» (earlier+1) ∧ ¬visual «rabbi-yaakov-b-acha» (earlier+1) earlier ↔ earlier<14 := by
  unfold visual calendar at *
  grind

end Talmud.MoonRenewal
