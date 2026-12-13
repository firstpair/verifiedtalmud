import VerifiedTalmud.Catalog

namespace Talmud.WidowMonths
open Catalog

/- SOURCE: Yevamot 43b:7–8.
MODELING: Rava’s proposed reading of Yose is challenged next. Compare only the numerical thirty-day and three-month waits, despite the distinct legal acts. Treat the latter length as a parameter. -/

def waits (r p : Person) (widow : Bool) (three elapsed : Nat) := r=rava ∧ p=«rabbi-yose-b-chalafta» ∧ elapsed<(if widow then 30 else three)

theorem gap (u n : Nat) : waits rava «rabbi-yose-b-chalafta» false u n ∧ ¬waits rava «rabbi-yose-b-chalafta» true u n ↔ 30≤n ∧ n<u := by
  simp [waits]; omega

theorem joint (u n : Nat) : waits rava «rabbi-yose-b-chalafta» false u n ∧ waits rava «rabbi-yose-b-chalafta» true u n ↔ n<min 30 u := by
  simp [waits]; omega

end Talmud.WidowMonths
