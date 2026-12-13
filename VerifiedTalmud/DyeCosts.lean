import VerifiedTalmud.Catalog

namespace Talmud.DyeCosts
open Catalog

/- SOURCE: Avodah Zarah 7a:1.
MODELING: Judah uses the lesser of expenditure and improvement for the dyer. Extend to equality where the two measures coincide. -/

def payment (p : Person) (cost gain : Nat) := if p=«rabbi-yehudah-b-ilai» then min cost gain else 0

theorem shortfall (c v : Nat) : c-payment «rabbi-yehudah-b-ilai» c v=c-v := by
  simp [payment]; omega

theorem change (c v : Nat) : payment «rabbi-yehudah-b-ilai» c (v+1)>payment «rabbi-yehudah-b-ilai» c v ↔ v<c := by
  simp [payment]; omega

end Talmud.DyeCosts
