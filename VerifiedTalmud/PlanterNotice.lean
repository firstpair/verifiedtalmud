import VerifiedTalmud.Catalog

namespace Talmud.PlanterNotice
open Catalog

/- SOURCE: Bava Metzia 109a:17.
MODELING: Rava approves the removal in the reported loss case despite absence of warning. Compare a hypothetical requirement for prior warning, without extending the ruling to other occupations. -/

def decision (p : Person) (loss : Prop) (removed : Prop) (approved : Prop) := p=rava ∧ (loss ∧ removed → approved)

def necessity (warned : Prop) (approved : Prop) := approved → warned

theorem testCase (loss : Prop) (warned : Prop) (removed : Prop) (approved : Prop) : decision rava loss removed approved → loss → removed → (¬necessity warned approved ↔ ¬warned) := by
  unfold decision necessity at *
  grind

theorem preservingBothStandards (loss : Prop) (warned : Prop) (removed : Prop) (approved : Prop) : decision rava loss removed approved → necessity warned approved → ¬warned → removed → ¬loss ∧ ¬approved := by
  unfold decision necessity at *
  grind

end Talmud.PlanterNotice
