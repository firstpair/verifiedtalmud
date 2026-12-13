import VerifiedTalmud.Catalog

namespace Talmud.SheizviInference
open Catalog
set_option autoImplicit false

def readings (p : Person) (j n : Prop) := p=«rav-sheizvi» ∧ (j ∧ ¬n)

theorem uniform (x : Prop) : ¬readings «rav-sheizvi» x x := by
  unfold readings at *
  grind

theorem inversion (j n : Prop) (x : readings «rav-sheizvi» j n) : (j ↔ ¬n) ∧ ¬readings «rav-sheizvi» n j := by
  unfold readings at *
  grind

end Talmud.SheizviInference
