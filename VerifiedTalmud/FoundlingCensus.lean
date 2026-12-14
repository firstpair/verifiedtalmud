import VerifiedTalmud.Catalog

namespace Talmud.FoundlingCensus
open Catalog

/- SOURCE: Yoma 84b:16.
MODELING: Model only the cited classification for sustenance as limited by Rav. Lineage is outside this test. Changes compare two hypothetical cities. -/

def support (p : Person) (israel : Nat) (other : Nat) := p=rav ∧ other≤israel

theorem effectOfNewcomers (israel : Nat) (other : Nat) (increase : Nat) : ¬support rav israel other → (support rav (israel+increase) other ↔ other-israel≤increase) := by
  unfold support at *
  grind

theorem fragileMajority (israel : Nat) (other : Nat) : support rav israel other → (¬support rav israel (other+1) ↔ israel=other) := by
  unfold support at *
  grind

end Talmud.FoundlingCensus
