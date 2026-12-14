import VerifiedTalmud.Catalog

namespace Talmud.PitDepth
open Catalog

/- SOURCE: Shabbat 8b:1–3.
MODELING: Take the suggested depth reading of the baraita. Depths are measured downward in handbreadths. The food lies within the pit. The compared reading uses only food depth. -/

def sameDomain (pit : Nat) := pit<10

def raised (food : Nat) := food<10

theorem sufficiency (pit : Nat) (food : Nat) : food≤pit → sameDomain pit → raised food := by
  unfold sameDomain raised at *
  grind

theorem falsePositives (pit : Nat) (food : Nat) : food≤pit → (¬(sameDomain pit ↔ raised food) ↔ 10≤pit ∧ food<10) := by
  unfold sameDomain raised at *
  grind

end Talmud.PitDepth
