import VerifiedTalmud.Catalog

namespace Talmud.MonthlySupport
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:1:1–2.
MODELING: Use Lakish’s installment analogy with twelve payments per year. Apply only its timing to a five-year term. One unit denotes a monthly installment. -/

def owed (p : Person) (months : Nat) := if p=«rabbi-shimon-b-lakish» then min months (5*12) else 0

theorem step (n : Nat) : owed «rabbi-shimon-b-lakish» (n+1)>owed «rabbi-shimon-b-lakish» n ↔ n<60 := by
  simp [owed]; omega

theorem overlap (delay : Nat) (h : delay≤60) : owed «rabbi-shimon-b-lakish» 60 + owed «rabbi-shimon-b-lakish» (60-delay) + delay = 120 := by
  simp [owed]; omega

end Talmud.MonthlySupport
