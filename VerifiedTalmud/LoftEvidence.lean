import VerifiedTalmud.Catalog

namespace Talmud.LoftEvidence
open Catalog

/- SOURCE: Gittin 6a:1–3.
MODELING: The proof for Ashi contrasts simultaneous auditory indicators with an assumed sight requirement, holding the remaining conditions fixed. -/

def hearing (p : Person) (quill : Prop) (scroll : Prop) (valid : Prop) := p=«rav-ashi» ∧ (quill ∧ scroll → valid)

def sight (visual : Prop) (valid : Prop) := valid → visual

theorem nonvisualCase (visual : Prop) (quill : Prop) (scroll : Prop) (valid : Prop) : hearing «rav-ashi» quill scroll valid → ¬visual → quill → scroll → ¬sight visual valid := by
  unfold hearing sight at *
  grind

theorem evidenceShortfall (quill : Prop) (scroll : Prop) (valid : Prop) : hearing «rav-ashi» quill scroll valid → ¬valid → ¬quill ∨ ¬scroll := by
  unfold hearing at *
  grind

end Talmud.LoftEvidence
