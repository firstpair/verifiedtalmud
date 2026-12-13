import VerifiedTalmud.Catalog

namespace Talmud.CompletionCredit
open Catalog

/- SOURCE: Sotah 13b:6.
MODELING: Hama’s as-if attribution in a task completed by another. Distinguish counted contribution from narrative credit. Assume two contributors and additive work units. -/

def completion (p : Person) (firstWork : Nat) (lastWork : Nat) (total : Nat) (credited : Nat) := p=«rabbi-hama-b-r-hanina» ∧ firstWork>0 ∧ lastWork>0 ∧ total=firstWork+lastWork ∧ credited=total

theorem creditedSurplus (firstWork : Nat) (lastWork : Nat) (total : Nat) (credited : Nat) : completion «rabbi-hama-b-r-hanina» firstWork lastWork total credited → credited-lastWork=firstWork ∧ lastWork<credited := by
  unfold completion at *
  grind

theorem noDoubleCounting (firstWork : Nat) (lastWork : Nat) (total : Nat) (credited : Nat) : completion «rabbi-hama-b-r-hanina» firstWork lastWork total credited → total<firstWork+credited := by
  unfold completion at *
  grind

end Talmud.CompletionCredit
