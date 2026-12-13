import VerifiedTalmud.Catalog

namespace Talmud.SeparateHeirAccounts
open Catalog

/- SOURCE: Bava Kamma 42b:20.
MODELING: In the quoted baraita, group the two personal claims together and keep the other payment separate. Count each side's potential heirs with that side without deciding the later inheritance objection. -/

def division (damages : Nat) (pain : Nat) (otherAward : Nat) (wifeSide : Nat) (husbandSide : Nat) := wifeSide=damages+pain ∧ husbandSide=otherAward

theorem conservation (damages : Nat) (pain : Nat) (otherAward : Nat) (wifeSide : Nat) (husbandSide : Nat) : division damages pain otherAward wifeSide husbandSide → wifeSide+husbandSide=damages+pain+otherAward := by
  unfold division at *
  grind

theorem equalAwards (damages : Nat) (pain : Nat) (otherAward : Nat) (wifeSide : Nat) (husbandSide : Nat) : division damages pain otherAward wifeSide husbandSide → (wifeSide=husbandSide ↔ otherAward=damages+pain) := by
  unfold division at *
  grind

end Talmud.SeparateHeirAccounts
