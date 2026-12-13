import VerifiedTalmud.Catalog

namespace Talmud.WingInspectionDispute
open Catalog

/- SOURCE: Chullin 57a:3.
MODELING: Consider only the disputed wing case and hold other eligibility conditions fixed. Treat a favorable inspection as removing the doubt on the inspection view, without equating absence of an inspection to a failed one. -/

def concern (p : Person) (dislocated : Prop) := p=rav ∧ dislocated

def cleared (p : Person) (dislocated : Prop) (examined : Prop) (clear : Prop) := p=«shmuel-(amora)» ∧ dislocated ∧ examined ∧ clear

def needsExam (p : Person) (dislocated : Prop) (examined : Prop) := p=«rabbi-yochanan-b-napacha» ∧ dislocated ∧ ¬examined

theorem unresolvedClass (dislocated : Prop) (examined : Prop) (clear : Prop) : concern rav dislocated ∧ ¬cleared «shmuel-(amora)» dislocated examined clear ∧ ¬needsExam «rabbi-yochanan-b-napacha» dislocated examined ↔ dislocated ∧ examined ∧ ¬clear := by
  unfold concern cleared needsExam at *
  grind

theorem noPresumptiveClearance (dislocated : Prop) (examined : Prop) (clear : Prop) : dislocated → clear → (cleared «shmuel-(amora)» dislocated examined clear ↔ ¬needsExam «rabbi-yochanan-b-napacha» dislocated examined) ∧ concern rav dislocated := by
  unfold concern cleared needsExam at *
  grind

end Talmud.WingInspectionDispute
