import VerifiedTalmud.Catalog

namespace Talmud.TitheEnumeration
open Catalog

/- SOURCE: Keritot 4b:29–31.
MODELING: Model distinct liability counts for grain, wine and oil versus a common prohibition. Each contribution is zero or one. The redundancy argument is challenged in the final clause. -/

def splitCase (grain : Nat) (wine : Nat) (oil : Nat) (total : Nat) := grain≤1 ∧ wine≤1 ∧ oil≤1 ∧ total=grain+wine+oil

theorem threefoldWitness (grain : Nat) (wine : Nat) (oil : Nat) (total : Nat) : splitCase grain wine oil total → (total=3 ↔ grain=1 ∧ wine=1 ∧ oil=1) := by
  unfold splitCase at *
  grind

theorem whenASingleCountFails (grain : Nat) (wine : Nat) (oil : Nat) (total : Nat) : splitCase grain wine oil total → (1<total ↔ grain+wine=2 ∨ wine+oil=2 ∨ grain+oil=2) := by
  unfold splitCase at *
  grind

end Talmud.TitheEnumeration
