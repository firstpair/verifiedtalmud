import VerifiedTalmud.Catalog

namespace Talmud.SyrianTransfer
open Catalog
set_option autoImplicit false

def transfer (p : Person) (t r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬t → ¬r)

theorem syria (t r : Prop) (x : transfer «rabbi-yehudah-b-ilai» t r) : (r → t) ∧ (¬t → ¬transfer «rabbi-yehudah-b-ilai» t True) := by
  unfold transfer at *
  grind

theorem limit (t : Prop) : (transfer «rabbi-yehudah-b-ilai» t True ∧ transfer «rabbi-yehudah-b-ilai» t False) ↔ t := by
  unfold transfer at *
  grind

end Talmud.SyrianTransfer
