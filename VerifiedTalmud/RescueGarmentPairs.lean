import VerifiedTalmud.Catalog

namespace Talmud.RescueGarmentPairs
open Catalog

/- SOURCE: Shabbat 120a:8.
MODELING: Count entries in Rabbi Yose's eighteen garments by individual garments rather than sets. The list explicitly pairs four items and closes with three single items. Treat the size of the initial single group as unknown to check the parsing. Do not decide how many trips are allowed. -/

def inventory (p : Person) (singles : Nat) (pairs : Nat) := p=«rabbi-yose-b-chalafta» ∧ singles+2*pairs+3=18

theorem initialListSize (singles : Nat) (pairs : Nat) : inventory «rabbi-yose-b-chalafta» singles pairs → pairs=4 → singles=7 := by
  unfold inventory at *
  grind

theorem countingSetsInstead (singles : Nat) (pairs : Nat) (missing : Nat) : inventory «rabbi-yose-b-chalafta» singles pairs → (singles+pairs+3+missing=18 ↔ missing=pairs) := by
  unfold inventory at *
  grind

end Talmud.RescueGarmentPairs
