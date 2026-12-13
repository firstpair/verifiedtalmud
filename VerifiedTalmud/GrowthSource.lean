import VerifiedTalmud.Catalog

namespace Talmud.GrowthSource
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:3:10.
MODELING: Jonah distinguishes dependence on the attachment from self-sustaining growth. Compare the whole-fruit threshold and the proposed proportional reckoning without deciding the reciprocal case. -/

def whole (p : Person) (oldMass : Nat) (growth : Nat) (olive : Nat) := p=«rabbi-yonah» ∧ olive≤oldMass+growth

def portion (oldMass : Nat) (olive : Nat) := olive≤oldMass

theorem disputedIncrement (oldMass : Nat) (growth : Nat) (olive : Nat) : whole «rabbi-yonah» oldMass growth olive ∧ ¬portion oldMass olive ↔ oldMass<olive ∧ olive-oldMass≤growth := by
  unfold whole portion at *
  grind

theorem persistentShortfall (oldMass : Nat) (growth : Nat) (olive : Nat) : ¬whole «rabbi-yonah» oldMass growth olive → ¬portion oldMass olive ∧ growth<olive-oldMass := by
  unfold whole portion at *
  grind

end Talmud.GrowthSource
