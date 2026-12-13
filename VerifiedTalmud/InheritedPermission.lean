import VerifiedTalmud.Catalog

namespace Talmud.InheritedPermission
open Catalog

/- SOURCE: Ketubot 78b:2–5.
MODELING: Model the two formulations attributed to Gamliel in Pappa’s solution for older property sold after marriage. A retrospective validation alone leaves prior permission open. -/

def report (r p : Person) (strong permit valid : Prop) := r=«rav-pappa» ∧ p=«rabban-gamliel» ∧ valid ∧ (strong → permit)

theorem included (a b : Prop) (h : report «rav-pappa» «rabban-gamliel» True a b) : report «rav-pappa» «rabban-gamliel» False a b := by
  unfold report at *
  grind

theorem gap (a b : Prop) : report «rav-pappa» «rabban-gamliel» False a b ∧ ¬report «rav-pappa» «rabban-gamliel» True a b ↔ ¬a ∧ b := by
  unfold report at *
  grind

end Talmud.InheritedPermission
