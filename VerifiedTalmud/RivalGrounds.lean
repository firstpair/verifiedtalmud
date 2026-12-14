import VerifiedTalmud.Catalog

namespace Talmud.RivalGrounds
open Catalog

/- SOURCE: Yevamot 71a:7–9.
MODELING: Count the missing act and its bodily nature separately, children and servants as one shared consequence. This gives five considerations against three for mourning. Test robustness under omitted reasons or additional rival ones. Rava’s textual criterion remains independent. -/

def numerical (omitted : Nat) (added : Nat) := 3+added<5-omitted

def combined (p : Person) (omitted : Nat) (added : Nat) (distinctive : Prop) := p=rava ∧ (distinctive ∨ 3+added<5-omitted)

theorem robustnessMargin (omitted : Nat) (added : Nat) : numerical omitted added ↔ omitted+added≤1 := by
  unfold numerical at *
  grind

theorem whenTheTextIsDecisive (omitted : Nat) (added : Nat) (distinctive : Prop) : combined rava omitted added distinctive ∧ ¬numerical omitted added ↔ distinctive ∧ 2≤omitted+added := by
  unfold numerical combined at *
  grind

end Talmud.RivalGrounds
