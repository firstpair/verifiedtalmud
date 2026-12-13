import VerifiedTalmud.Catalog

namespace Talmud.BeforeAtonementAgreement
open Catalog

/- SOURCE: Temurah 20b:12.
MODELING: Model only the implication in Nahman's report of agreement before atonement. An actual difference is possible only on the other side of the boundary, not obligatory in every case. -/

def report (p : Person) (atonement : Nat) (decision : Nat) (firstAllows : Prop) (secondAllows : Prop) := p=«rav-nachman-b-yaakov» ∧ (decision<atonement → firstAllows ∧ secondAllows)

theorem datingADisagreement (atonement : Nat) (decision : Nat) (firstAllows : Prop) (secondAllows : Prop) : report «rav-nachman-b-yaakov» atonement decision firstAllows secondAllows → ¬(firstAllows ↔ secondAllows) → atonement≤decision := by
  unfold report at *
  grind

theorem notAConverse (atonement : Nat) : 0<atonement → report «rav-nachman-b-yaakov» atonement 0 True True ∧ report «rav-nachman-b-yaakov» atonement (atonement+1) True True := by
  unfold report at *
  grind

end Talmud.BeforeAtonementAgreement
