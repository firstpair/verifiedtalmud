import VerifiedTalmud.Catalog

namespace Talmud.SequentialRelease
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:13:3.
MODELING: Restrict to the last two successive status changes in Meir’s illustration. Use ordered event indices, with births distinct from the acts of release. -/

def interim (p : Person) (maternal : Nat) (paternal : Nat) (birth : Nat) := p=«rabbi-meir» ∧ maternal<birth ∧ birth<paternal

def later (p : Person) (maternal : Nat) (paternal : Nat) (birth : Nat) := p=«rabbi-meir» ∧ maternal<paternal ∧ paternal<birth

theorem exhaustiveSplit (maternal : Nat) (paternal : Nat) (birth : Nat) : maternal<paternal → maternal<birth → birth≠paternal → (interim «rabbi-meir» maternal paternal birth ∨ later «rabbi-meir» maternal paternal birth) ∧ ¬(interim «rabbi-meir» maternal paternal birth ∧ later «rabbi-meir» maternal paternal birth) := by
  unfold interim later at *
  grind

theorem noMiddleBirth (maternal : Nat) (paternal : Nat) (birth : Nat) : paternal=maternal+1 → ¬interim «rabbi-meir» maternal paternal birth := by
  unfold interim at *
  grind

end Talmud.SequentialRelease
