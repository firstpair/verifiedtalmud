import VerifiedTalmud.Catalog

namespace Talmud.JourneyCorrection
open Catalog

/- SOURCE: Sanhedrin 95a:2.
MODELING: After Yohanan’s synonym explanation removes the disputed lion term from the geographical list, split the crossing phrase into two names. Model restoration of a ten-place list. -/

def account (p : Person) (others : Nat) (target : Nat) := p=«rabbi-yochanan-b-napacha» ∧ target=10 ∧ others+2=target

theorem oneShort (others : Nat) (target : Nat) : account «rabbi-yochanan-b-napacha» others target → target-(others+1)=1 := by
  unfold account at *
  grind

theorem uniqueRepair (others : Nat) (target : Nat) (count : Nat) : account «rabbi-yochanan-b-napacha» others target → others+count=target → count=2 := by
  unfold account at *
  grind

end Talmud.JourneyCorrection
