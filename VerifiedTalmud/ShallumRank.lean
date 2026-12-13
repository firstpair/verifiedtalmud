import VerifiedTalmud.Catalog

namespace Talmud.ShallumRank
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:3:7.
MODELING: Yohanan’s identification permits two ranks for one referent by distinguishing birth order from royal succession. -/

def rank (p : Person) (birth : Nat) (reign : Nat) := p=«rabbi-yochanan-b-napacha» ∧ birth=3 ∧ reign=4

theorem singleRankImpossible (birth : Nat) (reign : Nat) (other : Nat) : rank «rabbi-yochanan-b-napacha» birth reign → ¬(other=birth ∧ other=reign) := by
  unfold rank at *
  grind

theorem interveningPosition (birth : Nat) (reign : Nat) (other : Nat) : rank «rabbi-yochanan-b-napacha» birth reign → birth+1=reign ∧ ¬(birth<other ∧ other<reign) := by
  unfold rank at *
  grind

end Talmud.ShallumRank
