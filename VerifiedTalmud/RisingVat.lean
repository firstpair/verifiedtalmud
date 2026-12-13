import VerifiedTalmud.Catalog

namespace Talmud.RisingVat
open Catalog
set_option autoImplicit false

def route (p : Person) (r v s : Prop) := p=«rav-huna» ∧ r ∧ (v ∨ s)

theorem contact (r v : Prop) : route «rav-huna» r v False ↔ r ∧ v := by
  unfold route at *
  grind

theorem proof (r v s : Prop) (x : route «rav-huna» r v s) : ¬v → s ∧ r := by
  unfold route at *
  grind

end Talmud.RisingVat
