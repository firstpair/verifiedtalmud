import VerifiedTalmud.Catalog

namespace Talmud.JudahHonor
open Catalog

/- SOURCE: Bava Kamma 17a:2–3.
MODELING: Judah cites 36,000 at Hezekiah’s funeral. Nehemiah adduces Ahab as a parallel. Test numerical distinctiveness only under the assumption that the parallel extends to numbers. -/

def judahHonor (p : Person) (other : Nat) (sameScale : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (sameScale → other=36000)

theorem criterion (other : Nat) (sameScale : Prop) (h : judahHonor «rabbi-yehudah-b-ilai» other sameScale) (l : other<36000) : ¬sameScale := by
  unfold judahHonor at *
  grind

theorem consequence : judahHonor «rabbi-yehudah-b-ilai» 35999 False ∧ judahHonor «rabbi-yehudah-b-ilai» 36001 False := by
  unfold judahHonor at *
  grind

end Talmud.JudahHonor
