import VerifiedTalmud.Catalog

namespace Talmud.WaterDeficit
open Catalog
set_option autoImplicit false

def volume (p : Person) (day : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then min day 8 else 3 * min day 7

theorem deficit (d : Nat) (h : d > 0) :
    volume «rabbi-yehudah-b-ilai» d < 3 * min d 7 := by
  simp [volume]
  omega

theorem maximum (d : Nat) :
    3 * min d 7 - volume «rabbi-yehudah-b-ilai» d = 14 ↔ d = 7 := by
  simp [volume]
  omega

end Talmud.WaterDeficit
