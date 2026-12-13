import VerifiedTalmud.Catalog

namespace Talmud.ScribesComparison
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:4:2.
MODELING: Two reports in Yohanan’s name. Model comparison of affection on an ordinal scale, with like read as equal. -/

def equalRule (p : Person) (oral : Nat) (written : Nat) := p=«rabbi-yochanan-b-napacha» ∧ oral=written

def greater (p : Person) (oral : Nat) (written : Nat) := p=«rabbi-shimon-b-abba» ∧ oral>written

theorem commonLowerBound (oral : Nat) (written : Nat) : equalRule «rabbi-yochanan-b-napacha» oral written ∨ greater «rabbi-shimon-b-abba» oral written ↔ written≤oral := by
  unfold equalRule greater at *
  grind

theorem tieBreaker (oral : Nat) (written : Nat) : written≤oral → (¬equalRule «rabbi-yochanan-b-napacha» oral written ↔ greater «rabbi-shimon-b-abba» oral written) := by
  unfold equalRule greater at *
  grind

end Talmud.ScribesComparison
