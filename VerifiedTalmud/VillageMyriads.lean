import VerifiedTalmud.Catalog

namespace Talmud.VillageMyriads
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:1:6.
MODELING: Yohanan’s sixty myriads are 600000 towns, unlike 60000 in the English. Assume a lower bound obtained by counting at least the population of the smallest per town. No demographic claim. -/

def region (p : Person) (towns : Nat) (smallest : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ towns=60*10000 ∧ 600000*smallest≤total

theorem translationShortfall (towns : Nat) (smallest : Nat) (total : Nat) : region «rabbi-yochanan-b-napacha» towns smallest total → 0<smallest → 60000*smallest<total := by
  unfold region at *
  grind

theorem recoverMinimumLimit (towns : Nat) (smallest : Nat) (total : Nat) : region «rabbi-yochanan-b-napacha» towns smallest total → total<towns → smallest=0 := by
  unfold region at *
  grind

end Talmud.VillageMyriads
