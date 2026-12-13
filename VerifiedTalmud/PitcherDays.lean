import VerifiedTalmud.Catalog

namespace Talmud.PitcherDays
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 4:5:1.
MODELING: For the High Priest compare the center route and gold pitcher according to Judah and the anonymous specification. Assume each sampled day involves the High Priest in both actions. Count observable distinctions, without modeling quantities of incense. -/

def special (report : Option Person) (today : Prop) :=
  today ∨ report=some «rabbi-yehudah-b-ilai»
def observations (report : Option Person) (ordinary festival : Nat) :=
  2*festival + if report=some «rabbi-yehudah-b-ilai» then 2*ordinary else 0

theorem informative (d : Prop) :
    (special none d ↔ special (some «rabbi-yehudah-b-ilai») d) ↔ d := by
  simp [special]

theorem recover (n k : Nat) :
    observations (some «rabbi-yehudah-b-ilai») n k - observations none n k = 2*n := by
  simp [observations]

theorem identify (a b c d : Nat) :
    (observations none a b = observations none c d ∧
    observations (some «rabbi-yehudah-b-ilai») a b = observations (some «rabbi-yehudah-b-ilai») c d)
      ↔ a=c ∧ b=d := by
  simp [observations]
  omega

end Talmud.PitcherDays
