import VerifiedTalmud.Catalog

namespace Talmud.SacredStandard
open Catalog
set_option autoImplicit false

def analysis (p : Person) (o s h : Prop) := p=«rav-ashi» ∧ ((s → o ∨ h) ∧ ¬o)

theorem infer (o s h : Prop) (x : analysis «rav-ashi» o s h) (a : s) : h ∧ ¬(s → o) := by
  unfold analysis at *
  grind

theorem limited : analysis «rav-ashi» False True True ∧ analysis «rav-ashi» False False True := by
  unfold analysis at *
  grind

end Talmud.SacredStandard
