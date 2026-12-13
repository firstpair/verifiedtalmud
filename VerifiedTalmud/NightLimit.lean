import VerifiedTalmud.Catalog

namespace Talmud.NightLimit
open Catalog

/- SOURCE: Pesachim 120b:5–14.
MODELING: Use zero-based ticks during the first night. Place midnight at m and dawn at d and use open upper endpoints. The matza inference follows Rava under Eleazar ben Azariah only. -/

def firstNight (p : Person) (m d n : Nat) :=
  n<d ∧ (p=Person.akiva ∨ n<m)
def matza (p : Person) (m d n : Nat) := p=rava ∧ n<d ∧ n<m

theorem gap (m d n : Nat) : (firstNight Person.akiva m d n ∧ ¬firstNight «rabbi-elazar-b-azaryah» m d n) ↔ m≤n ∧ n<d := by
  have x : «rabbi-elazar-b-azaryah» ≠ Person.akiva := by decide
  simp [firstNight,x]; omega

theorem intersection (m d n : Nat) : matza rava m d n ↔ firstNight Person.akiva m d n ∧ firstNight «rabbi-elazar-b-azaryah» m d n := by
  have x : «rabbi-elazar-b-azaryah» ≠ Person.akiva := by decide
  unfold matza firstNight; grind

end Talmud.NightLimit
