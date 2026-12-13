import VerifiedTalmud.Catalog

namespace Talmud.SecondCredit
open Catalog
set_option autoImplicit false

def account (p : Person) (d a l : Prop) := p=«rav-zera» ∧ ((d → a) ∧ (a → l))

theorem chain (d a l : Prop) (x : account «rav-zera» d a l) : (d → l) ∧ (¬l → ¬d ∧ ¬a) := by
  unfold account at *
  grind

theorem limits (d : Prop) : account «rav-zera» d True True ∧ (account «rav-zera» d False True ↔ ¬d) := by
  unfold account at *
  grind

end Talmud.SecondCredit
