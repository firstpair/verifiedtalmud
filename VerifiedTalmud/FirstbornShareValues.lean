import VerifiedTalmud.Catalog
/-! 2a:12. Two cases in Rabbi Yehuda’s baraita. Values use half-units to avoid any rounding and exclude the separate repurchase penalty. -/
namespace Talmud.FirstbornShareValues
open Catalog

def priest (p : Person) (gave : Bool) (value : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then (if gave then 2 * value else value) else 0


theorem ratio (v : Nat) :
    priest «rabbi-yehudah-b-ilai» true v = 2 * priest «rabbi-yehudah-b-ilai» false v := by simp [priest]

theorem comparison (x y : Nat) :
    priest «rabbi-yehudah-b-ilai» true x ≤ priest «rabbi-yehudah-b-ilai» false y ↔ 2*x ≤ y := by simp [priest]

end Talmud.FirstbornShareValues
