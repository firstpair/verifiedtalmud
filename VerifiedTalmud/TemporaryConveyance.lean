import VerifiedTalmud.Catalog

namespace Talmud.TemporaryConveyance
open Catalog
set_option autoImplicit false

def permanent (p : Person) (t d e : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬t ∧ (e → d)

theorem counterexample (d : Prop) : permanent «rav-nachman-b-yaakov» False d False ∧ (¬permanent «rav-nachman-b-yaakov» False d True ↔ ¬d) := by
  unfold permanent at *
  grind

theorem contrast (t e : Prop) (h : permanent «rav-nachman-b-yaakov» t False e) : ¬t ∧ ¬e ∧ ¬permanent «rav-nachman-b-yaakov» True False e := by
  unfold permanent at *
  grind

end Talmud.TemporaryConveyance
