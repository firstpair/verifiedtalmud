import VerifiedTalmud.Catalog

namespace Talmud.DiasporaDistribution
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:5:5.
MODELING: Count the three described groups in Samuel bar Nahman’s teaching, each counted once under one destination. -/

def account (p : Person) (river : Nat) (cloud : Nat) (daphne : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ river+cloud+daphne=3 ∧ 0<river ∧ 0<cloud ∧ 0<daphne

theorem completeAllocation (river : Nat) (cloud : Nat) (daphne : Nat) : account «rabbi-shmuel-b-nahmani» river cloud daphne → river=1 ∧ cloud=1 ∧ daphne=1 := by
  unfold account at *
  grind

theorem missingReturn (river : Nat) (cloud : Nat) (daphne : Nat) : account «rabbi-shmuel-b-nahmani» river cloud daphne → river+daphne<3 ∧ 3-(river+daphne)=cloud := by
  unfold account at *
  grind

end Talmud.DiasporaDistribution
