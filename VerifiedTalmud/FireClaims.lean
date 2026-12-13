import VerifiedTalmud.Catalog

namespace Talmud.FireClaims
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 1:2:2.
MODELING: The final explanation lists five heads. Compare an award limited to direct damage with the full account without attributing the anonymous resolution to Jeremiah. -/

def account (damage : Nat) (pain : Nat) (cure : Nat) (wages : Nat) (shame : Nat) (total : Nat) := total=damage+pain+cure+wages+shame

theorem omittedHeads (damage : Nat) (pain : Nat) (cure : Nat) (wages : Nat) (shame : Nat) (total : Nat) : account damage pain cure wages shame total → (total=damage ↔ pain=0 ∧ cure=0 ∧ wages=0 ∧ shame=0) := by
  unfold account at *
  grind

theorem recoverLosses (damage : Nat) (pain : Nat) (cure : Nat) (wages : Nat) (shame : Nat) (total : Nat) : account damage pain cure wages shame total → total-(damage+cure)=pain+wages+shame := by
  unfold account at *
  grind

end Talmud.FireClaims
