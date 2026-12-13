import VerifiedTalmud.Catalog

namespace Talmud.PublicFunding
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 7:3:7.
MODELING: Yohanan distinguishes a public obligation from its funding mechanism. Assume two nonoverlapping funding sources with exact coverage. -/

def account (p : Person) (cost : Nat) (levy : Nat) (treasury : Nat) := p=«rabbi-yochanan-b-napacha» ∧ levy+treasury=cost

def enactment (cost : Nat) (treasury : Nat) := treasury=cost

theorem noSeparateLevy (cost : Nat) (levy : Nat) (treasury : Nat) : account «rabbi-yochanan-b-napacha» cost levy treasury → (enactment cost treasury ↔ levy=0) := by
  unfold account enactment at *
  grind

theorem residualAssessment (cost : Nat) (levy : Nat) (treasury : Nat) : account «rabbi-yochanan-b-napacha» cost levy treasury → treasury<cost → levy=cost-treasury ∧ 0<levy := by
  unfold account at *
  grind

end Talmud.PublicFunding
