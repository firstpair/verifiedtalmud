import VerifiedTalmud.Catalog

namespace Talmud.LinkedDeclarations
open Catalog

/- SOURCE: Nazir 22b:8–9.
MODELING: Abaye preserves the text by distinguishing a dependent declaration from an independent one. Test the husband’s initial undertaking at the moment of response only. -/

def linkedDeclarations (p : Person) (linked : Prop) (assent : Prop) := p=abaye ∧ (¬linked ∨ assent)

theorem criterion (linked : Prop) : linkedDeclarations abaye linked True ∧ ¬linkedDeclarations abaye linked False ↔ linked := by
  unfold linkedDeclarations at *
  grind

theorem consequence (linked : Prop) (assent : Prop) : ¬linkedDeclarations abaye linked assent ↔ linked ∧ ¬assent := by
  unfold linkedDeclarations at *
  grind

end Talmud.LinkedDeclarations
