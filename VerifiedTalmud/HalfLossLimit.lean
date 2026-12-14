import VerifiedTalmud.Catalog

namespace Talmud.HalfLossLimit
open Catalog

/- SOURCE: Bava Kamma 34b:10–11.
MODELING: Model Rava’s explanation of Yehuda as a ceiling of half the decline. Express amounts in common integral units, with no rounding assumption beyond the ceiling. -/

def bound (reader teacher : Person) (a b n : Nat) := reader=rava ∧ teacher=«rabbi-yehudah-b-ilai» ∧ 2*n≤a-b

theorem appraisalBound (prior : Nat) (remaining : Nat) (payment : Nat) : 0<payment → (bound rava «rabbi-yehudah-b-ilai» prior remaining payment ↔ remaining+2*payment≤prior) := by
  unfold bound at *
  grind

theorem maximalAward (prior : Nat) (remaining : Nat) (payment : Nat) : bound rava «rabbi-yehudah-b-ilai» prior remaining payment → ¬bound rava «rabbi-yehudah-b-ilai» prior remaining (payment+1) → prior-remaining-2*payment≤1 := by
  unfold bound at *
  grind

end Talmud.HalfLossLimit
