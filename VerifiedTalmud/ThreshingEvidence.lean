import VerifiedTalmud.Catalog

namespace Talmud.ThreshingEvidence
open Catalog
set_option autoImplicit false

def evidence (p : Person) (f l s c : Prop) := p=«rav-chisda» ∧ (f → ¬l) ∧ (s → l ∨ c)

theorem infer (f l s c : Prop) (a : evidence «rav-chisda» f l s c) (x : f) (y : s) : c ∧ ¬l := by
  unfold evidence at *
  grind

theorem casual (f s c : Prop) : (evidence «rav-chisda» f False s c ∧ evidence «rav-chisda» f False s (¬c)) ↔ ¬s := by
  unfold evidence at *
  grind

end Talmud.ThreshingEvidence
