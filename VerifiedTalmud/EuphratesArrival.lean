import VerifiedTalmud.Catalog

namespace Talmud.EuphratesArrival
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 3:1:6.
MODELING: Samuel bar Nahman’s qualification of the diaspora justification for intercalation. Only eligibility under this specific ground is modeled. -/

def original (departed : Prop) (arrived : Prop) := departed ∧ ¬arrived

def qualified (p : Person) (departed : Prop) (arrived : Prop) (river : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ departed ∧ ¬arrived ∧ river

theorem earlyJourney (departed : Prop) (arrived : Prop) (river : Prop) : original departed arrived ∧ ¬qualified «rabbi-shmuel-b-nahmani» departed arrived river ↔ departed ∧ ¬arrived ∧ ¬river := by
  unfold original qualified at *
  grind

theorem arrivalLimit (departed : Prop) (arrived : Prop) : arrived → ¬qualified «rabbi-shmuel-b-nahmani» departed arrived True := by
  unfold qualified at *
  grind

end Talmud.EuphratesArrival
