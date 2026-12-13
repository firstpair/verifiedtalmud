import VerifiedTalmud.Catalog

namespace Talmud.InquiryUnion
open Catalog
set_option autoImplicit false

def presume (p : Person) (r d e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → e) ∧ (d → e))

theorem test (r d : Prop) : (∀ e : Prop, presume «rabbi-yochanan-b-napacha» r d e → e) ↔ r ∨ d := by
  unfold presume at *
  constructor
  · intro f
    have a := f False
    grind
  · grind

theorem knowledge (d e : Prop) (x : presume «rabbi-yochanan-b-napacha» True d e) : presume «rabbi-yochanan-b-napacha» True (¬d) e ∧ ((e → d) ↔ d) := by
  unfold presume at *
  grind

end Talmud.InquiryUnion
