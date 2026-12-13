import VerifiedTalmud.Catalog

namespace Talmud.SunsetVows
open Catalog

/- SOURCE: Shabbat 157a:11.
MODELING: A positive day length in ticks, origin at nightfall, hearing assumed at the vow, endpoints excluded. Compare the ordinary calendar day with the full elapsed period. No ruling on Sabbath necessity. -/

def rolling (p : Person) (day heard now : Nat) :=
  (p = «rabbi-yose-b-yehudah» ∨ p = «rabbi-elazar-b-shimon») ∧
  heard ≤ now ∧ now < heard+day
def civil (day heard now : Nat) := heard ≤ now ∧ now < day

theorem window (d h n : Nat) (within : h < d) :
    (rolling «rabbi-yose-b-yehudah» d h n ∧ ¬ civil d h n) ↔
      d ≤ n ∧ n < d+h := by
  simp [rolling,civil]
  <;> omega

theorem coincidence (d h : Nat) (within : h < d) :
    (∀ n, rolling «rabbi-elazar-b-shimon» d h n ↔ civil d h n) ↔ h=0 := by
  constructor
  · intro all
    have x := all d
    simp [rolling,civil] at x
    omega
  · rintro rfl n
    simp [rolling,civil]

theorem lastTick (d : Nat) (long : 1 < d) :
    civil d (d-1) (d-1) ∧ ¬ civil d (d-1) d ∧
      rolling «rabbi-yose-b-yehudah» d (d-1) d ∧
      ¬ rolling «rabbi-elazar-b-shimon» d (d-1) (2*d-1) := by
  simp [civil,rolling]
  <;> omega

end Talmud.SunsetVows
