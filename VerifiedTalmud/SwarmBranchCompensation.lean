import VerifiedTalmud.Catalog

namespace Talmud.SwarmBranchCompensation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:2:3.
MODELING: Follow the Hebrew attribution to Ishmael son of Johanan ben Beroka. The English omits Ishmael. Model the court condition by exact compensatory value for the branch and a running outstanding balance. -/

def conditionRule (p : Person) (damage : Nat) (paid : Nat) (owed : Nat) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ paid+owed=damage

theorem noUncompensatedCompletion (damage : Nat) (paid : Nat) (owed : Nat) : conditionRule «rabbi-yishmael-b-yohanan-b-berokah» damage paid owed → 0<damage → paid=0 → 0<owed := by
  unfold conditionRule at *
  grind

theorem installments (damage : Nat) (paid : Nat) (owed : Nat) : conditionRule «rabbi-yishmael-b-yohanan-b-berokah» damage paid owed → ∀ nextPaid nextOwed, conditionRule «rabbi-yishmael-b-yohanan-b-berokah» damage nextPaid nextOwed → paid≤nextPaid → owed-nextOwed=nextPaid-paid := by
  unfold conditionRule at *
  grind

end Talmud.SwarmBranchCompensation
