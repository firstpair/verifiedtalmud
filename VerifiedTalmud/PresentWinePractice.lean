import VerifiedTalmud.Catalog

namespace Talmud.PresentWinePractice
open Catalog

/- SOURCE: Sanhedrin 22b:10–12.
MODELING: Compare the service-time analogy with the readiness concern. Abaye assigns the present permissive practice to Rabbi. Readiness marks the concern about rapid rebuilding. -/

def practice (p : Person) (service : Prop) (barred : Prop) := p=abaye ∧ ¬service ∧ ¬barred

def broader (service : Prop) (readiness : Prop) (barred : Prop) := service ∨ readiness → barred

theorem practicalConflict (service : Prop) (readiness : Prop) (barred : Prop) : practice abaye service barred → (broader service readiness barred ↔ ¬readiness) := by
  unfold practice broader at *
  grind

theorem additionalCases (service : Prop) (readiness : Prop) (barred : Prop) : (service → barred) ∧ ¬broader service readiness barred ↔ ¬service ∧ readiness ∧ ¬barred := by
  unfold broader at *
  grind

end Talmud.PresentWinePractice
