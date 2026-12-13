import VerifiedTalmud.Catalog

namespace Talmud.VesselBlessing
open Catalog
set_option autoImplicit false

def bless (p : Person) (r : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«rav-huna» ∧ ¬r

theorem switch (r : Prop) : bless «rabbi-yochanan-b-napacha» r ∧ ¬bless «rav-huna» r ↔ r := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-huna» := by decide
  unfold bless at *
  grind

theorem invariant (p : Person) (r : Prop) : bless p r ∧ bless p (¬r) ↔ p=«rabbi-yochanan-b-napacha» := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-huna» := by decide
  unfold bless at *
  grind

end Talmud.VesselBlessing
