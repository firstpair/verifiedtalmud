import VerifiedTalmud.Catalog

namespace Talmud.DeclarationDischarge
open Catalog

/- SOURCE: Yevamot 32a:4–5.
MODELING: Compare two versions of Rava’s account after discharge of a declaration. Only the first retains the confusion concern for the direct party. -/

def declarationDischarge (p : Person) (alternate : Prop) (coWife : Prop) := p=rava ∧ (alternate ∨ coWife)

theorem criterion (coWife : Prop) : declarationDischarge rava True coWife ∧ ¬declarationDischarge rava False coWife ↔ ¬coWife := by
  unfold declarationDischarge at *
  grind

theorem consequence (alternate : Prop) : declarationDischarge rava alternate True ∧ ¬declarationDischarge rava alternate False ↔ ¬alternate := by
  unfold declarationDischarge at *
  grind

end Talmud.DeclarationDischarge
