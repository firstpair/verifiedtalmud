import VerifiedTalmud.Catalog

namespace Talmud.MournerFormulas
open Catalog

/- SOURCE: Ketubot 8b:9.
MODELING: Abaye permits the retrospective variants. Model the pair of independent choices in one address. -/

def suitable (p : Person) (future : Prop) (last : Prop) := p=abaye ∧ ¬future ∧ ¬last

theorem singleCorrection (future : Prop) (last : Prop) : ¬suitable abaye future last → (suitable abaye False last ↔ future ∧ ¬last) := by
  unfold suitable at *
  grind

theorem bothCorrections (future : Prop) (last : Prop) : ¬suitable abaye False last ∧ ¬suitable abaye future False ↔ future ∧ last := by
  unfold suitable at *
  grind

end Talmud.MournerFormulas
