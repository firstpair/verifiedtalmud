import VerifiedTalmud.Catalog

namespace Talmud.PaschalKnowledge
open Catalog
set_option autoImplicit false

def consent (p : Person) (d k : Prop) := p=«rav-zera» ∧ (¬d ∨ k)

theorem distinction (k : Prop) : (consent «rav-zera» False k ∧ ¬consent «rav-zera» True k) ↔ ¬k := by
  unfold consent at *
  grind

theorem infer (d k : Prop) (x : ¬consent «rav-zera» d k) : d ∧ ¬k ∧ consent «rav-zera» (¬d) k := by
  unfold consent at *
  grind

end Talmud.PaschalKnowledge
