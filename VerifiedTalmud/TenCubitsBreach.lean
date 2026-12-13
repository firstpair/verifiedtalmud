import VerifiedTalmud.Catalog

namespace Talmud.TenCubitsBreach
open Catalog
set_option autoImplicit false

def differential (p : Person) (w : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 10<w

theorem repair (w r : Nat) (x : differential «rabbi-yehudah-b-ilai» w) : ¬differential «rabbi-yehudah-b-ilai» (w-r) ↔ w-10≤r := by
  unfold differential at *
  grind

theorem edge (w : Nat) : (¬differential «rabbi-yehudah-b-ilai» w ∧ differential «rabbi-yehudah-b-ilai» (w+1)) ↔ w=10 := by
  unfold differential at *
  grind

end Talmud.TenCubitsBreach
