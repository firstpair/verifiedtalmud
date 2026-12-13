import VerifiedTalmud.Catalog

namespace Talmud.DualReading
open Catalog

/- SOURCE: Niddah 21b:16–17.
MODELING: Zeira derives two consequences from the wording. Treat a direct internal observation on a par with an external one, with an intervening tube an independent exclusion. Test only these distinctions. -/

def included (p : Person) (internal : Prop) (external : Prop) (tube : Prop) := p=«rav-zera» ∧ ((internal ∨ external) ∧ ¬tube)

theorem criterion (internal : Prop) (external : Prop) (tube : Prop) : included «rav-zera» internal external tube ∧ ¬external ↔ internal ∧ ¬external ∧ ¬tube := by
  unfold included at *
  grind

theorem consequence (internal : Prop) (external : Prop) (tube : Prop) (h : internal ∨ external) : ¬included «rav-zera» internal external tube ↔ tube := by
  unfold included at *
  grind

end Talmud.DualReading
