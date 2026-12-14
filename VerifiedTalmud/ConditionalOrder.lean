import VerifiedTalmud.Catalog

namespace Talmud.ConditionalOrder
open Catalog

/- SOURCE: Gittin 75b:6–8.
MODELING: Assign integral clause positions to Rava’s preface, operative affirmative clause and final negative. The two negative occurrences play different roles. -/

def formula (p : Person) (preliminary : Nat) (positive : Nat) (negative : Nat) := p=rava ∧ preliminary<positive ∧ positive<negative

theorem singleNegativeImpossible (preliminary : Nat) (positive : Nat) (negative : Nat) : formula rava preliminary positive negative → preliminary+2≤negative ∧ preliminary≠negative := by
  unfold formula at *
  grind

theorem minimalSequence (preliminary : Nat) (positive : Nat) (negative : Nat) : negative=preliminary+2 → (formula rava preliminary positive negative ↔ positive=preliminary+1) := by
  unfold formula at *
  grind

end Talmud.ConditionalOrder
