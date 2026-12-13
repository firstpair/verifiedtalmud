import VerifiedTalmud.Catalog

namespace Talmud.ApameaBurden
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:5:8.
MODELING: Compare Ariston’s accepted delivery to the excluded import of heave. Model Hoshaia’s responsibility distinction on these two examples only. -/

def contrast (firstFruit : Prop) (ownerResponsible : Prop) (accepted : Prop) := (firstFruit ↔ ownerResponsible) ∧ (firstFruit ↔ accepted)

theorem commonDiagnostic (firstFruit : Prop) (ownerResponsible : Prop) (accepted : Prop) : contrast firstFruit ownerResponsible accepted → (accepted ↔ ownerResponsible) := by
  unfold contrast at *
  grind

theorem failedGeneralization (firstFruit : Prop) (ownerResponsible : Prop) (accepted : Prop) : contrast firstFruit ownerResponsible accepted → ¬ownerResponsible → ¬accepted ∧ ¬firstFruit := by
  unfold contrast at *
  grind

end Talmud.ApameaBurden
