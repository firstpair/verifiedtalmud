import VerifiedTalmud.Catalog

namespace Talmud.JubileeAccounting
open Catalog
set_option autoImplicit false

def cycles (p : Person) (j y : Nat) := p=«rav-nahman-b-yitzhak» ∧ y=50*j

theorem shift (j y : Nat) (h : cycles «rav-nahman-b-yitzhak» j y) : y-49*j=j ∧ y+1=49*j+j+1 := by
  unfold cycles at *
  grind

theorem difference (j y : Nat) (h : cycles «rav-nahman-b-yitzhak» j y) : (y=49*j ↔ j=0) ∧ y+7=49*j+7+j := by
  unfold cycles at *
  grind

end Talmud.JubileeAccounting
