import VerifiedTalmud.Catalog

namespace Talmud.SabbathDesignation
open Catalog
set_option autoImplicit false

def explain (p : Person) (y s d : Prop) := p=«mar-zutra-b-rav-nachman» ∧ y ∧ (s ∨ d)

theorem weak (y d : Prop) : explain «mar-zutra-b-rav-nachman» y False d ↔ y ∧ d := by
  unfold explain at *
  grind

theorem control (s d : Prop) : ¬explain «mar-zutra-b-rav-nachman» False s d ∧ (explain «mar-zutra-b-rav-nachman» True s False ↔ s) := by
  unfold explain at *
  grind

end Talmud.SabbathDesignation
