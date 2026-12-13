import VerifiedTalmud.Catalog

namespace Talmud.AirspaceEvidence
open Catalog

/- SOURCE: Shabbat 97a:11.
MODELING: The baraita locates Akiva’s dispute below ten. This records coverage by the citation, leaving higher cases undecided. -/

def disputed (p : Person) (height : Nat) := p=Person.akiva ∧ height<10

theorem exitInterval (height : Nat) (lift : Nat) : disputed Person.akiva height → (¬disputed Person.akiva (height+lift) ↔ 10-height≤lift) := by
  unfold disputed at *
  grind

theorem finalUnit (height : Nat) : disputed Person.akiva height ∧ ¬disputed Person.akiva (height+1) ↔ height=9 := by
  unfold disputed at *
  grind

end Talmud.AirspaceEvidence
