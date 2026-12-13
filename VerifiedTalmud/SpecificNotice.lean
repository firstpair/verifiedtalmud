import VerifiedTalmud.Catalog

namespace Talmud.SpecificNotice
open Catalog

/- SOURCE: Keritot 21b:14.
MODELING: Zeira distinguishes warning under the creeping-creature category from warning about blood. Use separate classifications for two cases each having just one warning. -/

def specificNotice (p : Person) (creature : Prop) (blood : Prop) (enough : Prop) := p=«rav-zera» ∧ ((creature ↔ ¬blood) ∧ (enough ↔ creature))

theorem criterion (creature : Prop) (blood : Prop) (enough : Prop) (h : specificNotice «rav-zera» creature blood enough) : (blood ↔ ¬enough) := by
  unfold specificNotice at *
  grind

theorem consequence (creature : Prop) (blood : Prop) (enough : Prop) : specificNotice «rav-zera» creature blood enough ↔ specificNotice «rav-zera» blood creature (¬enough) := by
  unfold specificNotice at *
  grind

end Talmud.SpecificNotice
