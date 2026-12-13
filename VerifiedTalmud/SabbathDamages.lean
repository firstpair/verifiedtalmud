import VerifiedTalmud.Catalog

namespace Talmud.SabbathDamages
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:2:1.
MODELING: Judah’s Sabbath-only status lapses after three qualifying Sabbaths. Express awards in half-units and assume the prior qualifying run is unbroken. -/

def award (p : Person) (sabbath : Bool) (run loss : Nat) :=
  if p=«rabbi-yehudah-b-ilai» ∧ sabbath=true ∧ run<3 then 2*loss else loss

theorem gap (r n : Nat) : (award «rabbi-yehudah-b-ilai» true r n ≠ award «rabbi-yehudah-b-ilai» false r n) ↔ r<3 ∧ 0<n := by
  simp [award]; omega

theorem step (r n : Nat) : award «rabbi-yehudah-b-ilai» true (r+1) n < award «rabbi-yehudah-b-ilai» true r n ↔ r=2 ∧ n>0 := by
  simp [award]; split <;> split <;> omega

end Talmud.SabbathDamages
