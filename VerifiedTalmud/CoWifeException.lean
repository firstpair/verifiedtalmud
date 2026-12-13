import VerifiedTalmud.Catalog

namespace Talmud.CoWifeException
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d e : Prop) := p=«rav-zera» ∧ ((d → e))

theorem counter (d e : Prop) (x : d) (k : ¬e) : ¬challenge «rav-zera» d e ∧ challenge «rav-zera» False e := by
  unfold challenge at *
  grind

theorem test (d e : Prop) : (¬challenge «rav-zera» d e ↔ d ∧ ¬e) ∧ (¬d → challenge «rav-zera» d True ∧ challenge «rav-zera» d False) := by
  unfold challenge at *
  grind

end Talmud.CoWifeException
