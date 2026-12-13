import VerifiedTalmud.Catalog

namespace Talmud.StationIntervals
open Catalog

/- SOURCE: Rosh Hashanah 23b:4.
MODELING: Use Johanan’s equal spacing for the reported thirty-two-parasang total. Model Abaye’s obstruction explanation as a nonnegative additional travel distance. Do not identify ancient routes with modern roads. -/

def length (p : Person) (gaps : Nat) := if p=«rabbi-yochanan-b-napacha» then 8*gaps else 0
def observed (p : Person) (extra : Nat) := if p=abaye then 32+extra else 32

theorem count (n : Nat) : length «rabbi-yochanan-b-napacha» n = 32 ↔ n=4 := by
  simp [length]; omega

theorem detour (d : Nat) : (∃ n, observed abaye d = length «rabbi-yochanan-b-napacha» (4+n)) ↔ d%8=0 := by
  simp [observed,length]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨d/8,by omega⟩

end Talmud.StationIntervals
