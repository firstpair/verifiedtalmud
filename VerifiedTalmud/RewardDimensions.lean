import VerifiedTalmud.Catalog

namespace Talmud.RewardDimensions
open Catalog

/- SOURCE: Berakhot 53b:27–29.
MODELING: Use separate ordinal scales for Yosei’s comparison of merit and the rival account’s comparison of speed. No harmonization of the reports is assumed. -/

def greater (p : Person) (blessRank : Nat) (amenRank : Nat) := p=«rabbi-yose-b-chalafta» ∧ blessRank<amenRank

def earlier (blessTime : Nat) (amenTime : Nat) := blessTime<amenTime

theorem oppositeRankings (blessRank : Nat) (amenRank : Nat) (blessTime : Nat) (amenTime : Nat) : greater «rabbi-yose-b-chalafta» blessRank amenRank → earlier blessTime amenTime → ¬(blessTime<amenTime → amenRank<blessRank) := by
  unfold greater earlier at *
  grind

theorem independence (blessRank : Nat) (blessTime : Nat) (amenTime : Nat) : earlier blessTime amenTime → ∃ n : Nat, greater «rabbi-yose-b-chalafta» blessRank n ∧ ¬greater «rabbi-yose-b-chalafta» n blessRank ∧ blessTime<amenTime := by
  intro h; exact ⟨blessRank+1,by unfold greater earlier at *; grind⟩

end Talmud.RewardDimensions
