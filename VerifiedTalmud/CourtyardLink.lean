import VerifiedTalmud.Catalog

namespace Talmud.CourtyardLink
open Catalog

/- SOURCE: Eruvin 7b:1–4.
MODELING: Sheshet distinguishes a joint eruv from the absence of one. Apply that distinction to the proposed reconciliation, isolating the alley prohibition from courtyard permission. -/

def courtyardLink (p : Person) (joint : Prop) (courtyard : Prop) (alley : Prop) := p=«rav-sheshet» ∧ (courtyard ∧ (alley ↔ joint))

theorem criterion (joint : Prop) : courtyardLink «rav-sheshet» joint True False ↔ ¬joint := by
  unfold courtyardLink at *
  grind

theorem consequence (joint : Prop) : courtyardLink «rav-sheshet» joint True True ↔ joint := by
  unfold courtyardLink at *
  grind

end Talmud.CourtyardLink
