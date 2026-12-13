import VerifiedTalmud.Catalog

namespace Talmud.ThreeMonthException
open Catalog

/- SOURCE: Yevamot 35a:3–4.
MODELING: Use Shmuel’s alternative three-month waiting report. Supply exemption as an input to avoid conflating the named categories across versions. -/

def threeMonthException (p : Person) (months : Nat) (exempt : Prop) := p=«shmuel-(amora)» ∧ (exempt ∨ 3≤months)

theorem criterion (months : Nat) : threeMonthException «shmuel-(amora)» months True ∧ ¬threeMonthException «shmuel-(amora)» months False ↔ months=0 ∨ months=1 ∨ months=2 := by
  unfold threeMonthException at *
  grind

theorem consequence (months : Nat) (exempt : Prop) : ¬threeMonthException «shmuel-(amora)» months exempt ∧ threeMonthException «shmuel-(amora)» (months+1) exempt ↔ months=2 ∧ ¬exempt := by
  unfold threeMonthException at *
  grind

end Talmud.ThreeMonthException
