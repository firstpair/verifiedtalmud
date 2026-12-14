import VerifiedTalmud.Catalog

namespace Talmud.RedemptionDoubleProof
open Catalog
set_option autoImplicit false

def evidence (p : Person) (s h c d : Prop) := p=«rav-nachman-b-yaakov» ∧ ((s → h) ∧ (c → ¬d))

theorem separate (s h c d : Prop) (x : evidence «rav-nachman-b-yaakov» s h c d) (k : ¬h) (l : d) : ¬s ∧ ¬c := by
  unfold evidence at *
  grind

theorem partialProof (s d : Prop) : evidence «rav-nachman-b-yaakov» s True False d ∧ evidence «rav-nachman-b-yaakov» False False True False := by
  unfold evidence at *
  grind

end Talmud.RedemptionDoubleProof
