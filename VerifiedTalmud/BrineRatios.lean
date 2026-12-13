import VerifiedTalmud.Catalog

namespace Talmud.BrineRatios
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:5:1–3.
MODELING: Take Judah’s quarter as a quarter-log in a two-seah keg, and test the reading of Yose’s sixteenth as a fraction of the keg. Parameterize the logs per seah because the original has fourteen where the English proposes twenty-four. The separate weight argument is left open. -/

def forbidden (p : Person) (logs q : Nat) :=
  (p=«rabbi-yehudah-b-ilai» ∧ 1≤q) ∨
  (p=«rabbi-yose-b-chalafta» ∧ 8*logs≤16*q)

theorem gap (l q : Nat) :
    (forbidden «rabbi-yehudah-b-ilai» l q ∧ ¬forbidden «rabbi-yose-b-chalafta» l q) ↔
    0<q ∧ 2*q<l := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [forbidden,n,Ne.symm n]
  omega

theorem textual (q : Nat) :
    (forbidden «rabbi-yose-b-chalafta» 14 q ∧ ¬forbidden «rabbi-yose-b-chalafta» 24 q) ↔
    7≤q ∧ q<12 := by
  have n : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [forbidden,n]
  omega

theorem weightCheck (l : Nat) :
    2*l*2*100=960*10 ↔ l=24 := by
  omega

end Talmud.BrineRatios
