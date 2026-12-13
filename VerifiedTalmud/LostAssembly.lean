import VerifiedTalmud.Catalog

namespace Talmud.LostAssembly
open Catalog

/- SOURCE: Sanhedrin 109b:12.
MODELING: Contrast Akiva's future exclusion with the lost object sought in the alternate reading. Seeking alone need not imply recovery. -/

def strictCase (p : Person) (lost : Prop) (share : Prop) := p=Person.akiva ∧ lost ∧ ¬share

def alternative (lost : Prop) (sought : Prop) := lost ∧ sought

theorem reconciliation (lost : Prop) (share : Prop) (sought : Prop) : alternative lost sought → (strictCase Person.akiva lost share ↔ ¬(sought → share)) := by
  unfold strictCase alternative at *
  grind

theorem differentOutcomes (lost : Prop) (sought : Prop) : alternative lost sought → strictCase Person.akiva lost False ∧ ¬strictCase Person.akiva lost True := by
  unfold strictCase alternative at *
  grind

end Talmud.LostAssembly
