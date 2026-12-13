import VerifiedTalmud.Catalog

namespace Talmud.ValleyReport
open Catalog
set_option autoImplicit false

def report (p : Person) (v j : Nat) := p=«rabbi-yehoshua-b-korha» ∧ (v=211 ∧ j=94)

theorem total (v j : Nat) (x : report «rabbi-yehoshua-b-korha» v j) : v+j=305 ∧ v-j=117 := by
  unfold report at *
  grind

theorem ratio (v j : Nat) (x : report «rabbi-yehoshua-b-korha» v j) : j+j<v ∧ v<j+j+j ∧ v-(j+j)=23 := by
  unfold report at *
  grind

end Talmud.ValleyReport
