import VerifiedTalmud.Catalog

namespace Talmud.SecondPerformance
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:1:3.
MODELING: Read the Meir analogy as transferring a duty to repeat within the initial three months, without deciding retrospective validity. -/

def argument (p : Person) (elapsed : Nat) (precedent : Prop) (transfer : Prop) (again : Prop) := p=«rabbi-meir» ∧ (precedent ∧ transfer ∧ elapsed<3 → again)

theorem noRepetition (elapsed : Nat) (precedent : Prop) (transfer : Prop) (again : Prop) : argument «rabbi-meir» elapsed precedent transfer again → precedent → transfer → ¬again → 3≤elapsed := by
  unfold argument at *
  grind

theorem lastContestedMonth (elapsed : Nat) : ¬argument «rabbi-meir» elapsed True True False ∧ argument «rabbi-meir» (elapsed+1) True True False ↔ elapsed=2 := by
  unfold argument at *
  grind

end Talmud.SecondPerformance
