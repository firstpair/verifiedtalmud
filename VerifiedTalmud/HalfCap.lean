import VerifiedTalmud.Catalog

namespace Talmud.HalfCap
open Catalog
set_option autoImplicit false

def cap (p : Person) (v r l : Nat) := p=«rabbi-yehudah-b-ilai» ∧ r≤v ∧ l+r≤2*(v-r)+2*r

theorem limit (v r l : Nat) (a : r≤v) : cap «rabbi-yehudah-b-ilai» v r l ↔ l+r≤2*v := by
  unfold cap at *
  grind

theorem appraisal : ¬cap «rabbi-yehudah-b-ilai» 20 4 100 ∧ (100+4=2*52) := by
  unfold cap at *
  grind

end Talmud.HalfCap
