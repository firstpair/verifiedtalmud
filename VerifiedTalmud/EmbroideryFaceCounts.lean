import VerifiedTalmud.Catalog

namespace Talmud.EmbroideryFaceCounts
open Catalog

/- SOURCE: Yoma 72b:19.
MODELING: Aggregate Rabbi Nehemiah's one-face needlework and two-face weaving descriptions over disjoint pieces, counting a designed face per piece separately. -/

def counts (p : Person) (needle : Nat) (woven : Nat) (pieces : Nat) (faces : Nat) := p=«rabbi-nehemiyah» ∧ pieces=needle+woven ∧ faces=needle+2*woven

theorem recoveringComposition (needle : Nat) (woven : Nat) (pieces : Nat) (faces : Nat) : counts «rabbi-nehemiyah» needle woven pieces faces → faces-pieces=woven ∧ 2*pieces-faces=needle := by
  unfold counts at *
  grind

theorem mixedWork (needle : Nat) (woven : Nat) (pieces : Nat) (faces : Nat) : counts «rabbi-nehemiyah» needle woven pieces faces → (0<needle ∧ 0<woven ↔ pieces<faces ∧ faces<2*pieces) := by
  unfold counts at *
  grind

end Talmud.EmbroideryFaceCounts
