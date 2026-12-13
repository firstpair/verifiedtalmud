import VerifiedTalmud.Catalog

namespace Talmud.OathHierarchy
open Catalog

/- SOURCE: Ketubot 87b:3–4.
MODELING: Rava gives two reasons to exclude a Torah oath in this case. Test whether either objection remains. Clearing them need not establish a Torah source. -/

def blocked (p : Person) (collects : Prop) (land : Prop) := p=rava ∧ (collects ∨ land)

theorem criterion (collects : Prop) (land : Prop) (h : land) : blocked rava collects land ∧ blocked rava False land := by
  unfold blocked at *
  grind

theorem consequence (collects : Prop) (land : Prop) : ¬blocked rava collects land ↔ ¬collects ∧ ¬land := by
  unfold blocked at *
  grind

end Talmud.OathHierarchy
