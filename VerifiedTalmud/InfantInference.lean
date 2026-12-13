import VerifiedTalmud.Catalog

namespace Talmud.InfantInference
open Catalog

/- SOURCE: Shabbat 136a:14–17.
MODELING: Compare the original and reformulated Abaye traditions on early infant viability. A disputed case allows either classification here, not a practical ruling. -/

def possible (p : Person) (revised accident viable : Prop) :=
 p=abaye ∧ ((revised ∧ (accident ∨ ¬viable)) ∨ (¬revised ∧ (¬accident ∨ viable)))

theorem common (a v : Prop) : possible abaye True a v ∧ possible abaye False a v ↔ (a ↔ v) := by
  unfold possible at *
  grind

theorem openCase (r a : Prop) : possible abaye r a True ∧ possible abaye r a False ↔ (r ↔ a) := by
  unfold possible at *
  grind

end Talmud.InfantInference
