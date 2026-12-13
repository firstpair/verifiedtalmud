import VerifiedTalmud.Catalog
/-! 99b:6. CALCULATION The ratio in Judah’s teaching, using 24 log per seah and four quarter-log units per log. -/
namespace Talmud.BrineProportion
open Catalog

def quarters (p : Person) (seah : Nat) := if p = «rabbi-yehudah-b-ilai» then seah*24*4 else 0

theorem gap : quarters «rabbi-yehudah-b-ilai» 2 < 200 ∧ 200 - quarters «rabbi-yehudah-b-ilai» 2 = 8 := by decide

theorem scale (n : Nat) :
    quarters «rabbi-yehudah-b-ilai» (2*n) + 8*n = 200*n := by simp [quarters]; omega

end Talmud.BrineProportion
