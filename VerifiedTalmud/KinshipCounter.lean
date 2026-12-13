import VerifiedTalmud.Catalog

namespace Talmud.KinshipCounter
open Catalog

/- SOURCE: Yevamot 77b:13–14.
MODELING: Yohanan invokes kinship prohibitions extending three generations for both sexes as a counterexample to inferring a sex exception from finite scope. Compare with a hypothetical restriction for males alone. -/

def kinshipCounter (p : Person) (level : Nat) (male : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (1≤level ∧ level≤3 ∧ ¬(male ∧ 1≤level ∧ level≤3))

theorem criterion (level : Nat) (male : Prop) : kinshipCounter «rabbi-yochanan-b-napacha» level male ↔ ¬male ∧ 1≤level ∧ level≤3 := by
  unfold kinshipCounter at *
  grind

theorem consequence (level : Nat) (male : Prop) : kinshipCounter «rabbi-yochanan-b-napacha» level male ∧ ¬kinshipCounter «rabbi-yochanan-b-napacha» (level+1) male ↔ level=3 ∧ ¬male := by
  unfold kinshipCounter at *
  grind

end Talmud.KinshipCounter
