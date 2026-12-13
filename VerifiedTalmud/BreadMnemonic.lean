import VerifiedTalmud.Catalog

namespace Talmud.BreadMnemonic
open Catalog

/- SOURCE: Menachot 96a:5–6.
MODELING: Use Judah’s first two mnemonic digits in handbreadths. Compute rectangular footprints without corners, whose heights are given separately in fingerbreadths. -/

def area (p : Person) (pairs showCount : Nat) := if p=«rabbi-yehudah-b-ilai» then pairs*(2*7*4)+showCount*(10*5) else 0

theorem excess (n : Nat) : area «rabbi-yehudah-b-ilai» n 0=area «rabbi-yehudah-b-ilai» 0 n+6*n := by
  simp [area]; omega

theorem ratio (a b : Nat) : area «rabbi-yehudah-b-ilai» a 0=area «rabbi-yehudah-b-ilai» 0 b ↔ 28*a=25*b := by
  simp [area]; omega

end Talmud.BreadMnemonic
