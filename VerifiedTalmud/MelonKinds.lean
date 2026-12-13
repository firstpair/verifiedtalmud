import VerifiedTalmud.Catalog

namespace Talmud.MelonKinds
open Catalog
set_option autoImplicit false

/- Same-type pairs remain within a kind under either reading.
   Restrict to edible produce and compare strictly better vs worse. -/
def permitted (p : Person) (cross better : Bool) :=
  (p ≠ «rabbi-yehudah-b-ilai» ∨ cross = false) ∧ better = true

def effective (p : Person) (cross : Bool) :=
  p ≠ «rabbi-yehudah-b-ilai» ∨ cross = false

theorem direction (a b : Bool) :
    effective «rabbi-yehudah-b-ilai» a ∧ ¬permitted «rabbi-yehudah-b-ilai» a b ↔ a=false ∧ b=false := by
  cases a <;> cases b <;> simp [effective,permitted]

theorem contrast (a b : Bool) :
    b = true ∧ ¬permitted «rabbi-yehudah-b-ilai» a b ↔ a=true ∧ b=true := by
  simp [permitted]
  grind

end Talmud.MelonKinds
