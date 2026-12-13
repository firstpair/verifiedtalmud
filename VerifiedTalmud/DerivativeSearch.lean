import VerifiedTalmud.Catalog

namespace Talmud.DerivativeSearch
open Catalog

/- SOURCE: Bava Kamma 2b:2–18.
MODELING: Pappa requires some unlike derivatives. At this stage horn has been excluded. Use the two remaining candidates proposed here, not a final classification. -/

def derivativeSearch (p : Person) (horn : Prop) (tooth : Prop) (foot : Prop) := p=«rav-pappa» ∧ ((horn ∨ tooth ∨ foot) ∧ ¬horn)

theorem criterion (horn : Prop) (foot : Prop) : derivativeSearch «rav-pappa» horn False foot ↔ ¬horn ∧ foot := by
  unfold derivativeSearch at *
  grind

theorem consequence : derivativeSearch «rav-pappa» False True False ∧ derivativeSearch «rav-pappa» False False True := by
  unfold derivativeSearch at *
  grind

end Talmud.DerivativeSearch
