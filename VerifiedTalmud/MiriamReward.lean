import VerifiedTalmud.Catalog

namespace Talmud.MiriamReward
open Catalog

/- SOURCE: Sotah 11a:3–4.
MODELING: Use the same kind of act, waiting, as in Rava’s reply about Miriam. Compare lengths under a common positive number of time units per hour with twenty-four hours per day as an illustrative convention. -/

def waiting (p : Person) (reward : Bool) (unit : Nat) :=
  if p=«miriam» ∧ reward=true then 7*(24*unit) else unit

theorem contrast (u : Nat) : waiting «miriam» false u < waiting «miriam» true u ↔ 0<u := by
  simp [waiting]; omega

theorem ratio (u : Nat) : waiting «miriam» true u - waiting «miriam» false u = 167*waiting «miriam» false u := by
  simp [waiting]; omega

end Talmud.MiriamReward
