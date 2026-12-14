import VerifiedTalmud.Catalog

namespace Talmud.MediationOffer
open Catalog
set_option autoImplicit false

def invitation (p : Person) (j c : Prop) := p=«rav-huna» ∧ (j ∧ c)

theorem contrast (j c : Prop) (x : invitation «rav-huna» j c) : ¬(c → ¬j) ∧ ¬(j → ¬c) := by
  unfold invitation at *
  grind

theorem choice (j c q : Prop) (x : invitation «rav-huna» j c) : (q ∧ c ∨ ¬q ∧ j) ∧ ¬(q ∧ c ∧ (¬q ∧ j)) := by
  unfold invitation at *
  grind

end Talmud.MediationOffer
