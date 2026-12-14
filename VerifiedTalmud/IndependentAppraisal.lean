import VerifiedTalmud.Catalog

namespace Talmud.IndependentAppraisal
open Catalog

/- SOURCE: Bava Kamma 49a:6–8.
MODELING: Use Rabba’s explanation of Shimon ben Gamliel as a hypothetical valuation case. Compare a nonnegative decrease with the proposed separate valuation of offspring. These are textual assumptions only. -/

def alternative (reader teacher : Person) (a b c d : Nat) := reader=«rabbah-b-nachmani» ∧ teacher=«rabban-shimon-b-gamliel-(ii)» ∧ a<b ∧ d=c

theorem undercount (prior : Nat) (later : Nat) (appraisal : Nat) (payment : Nat) : alternative «rabbah-b-nachmani» «rabban-shimon-b-gamliel-(ii)» prior later appraisal payment → 0<appraisal → prior-later<payment := by
  unfold alternative at *
  grind

theorem noRecoveryFromTotals (prior : Nat) (later : Nat) (appraisal : Nat) (payment : Nat) : prior<later → appraisal≠payment → alternative «rabbah-b-nachmani» «rabban-shimon-b-gamliel-(ii)» prior later appraisal appraisal ∧ alternative «rabbah-b-nachmani» «rabban-shimon-b-gamliel-(ii)» prior later payment payment ∧ appraisal≠payment := by
  unfold alternative at *
  grind

end Talmud.IndependentAppraisal
