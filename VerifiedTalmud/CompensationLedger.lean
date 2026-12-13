import VerifiedTalmud.Catalog

namespace Talmud.CompensationLedger
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 8:4:1.
MODELING: Take only the last case, compensation involving another owner’s enslaved person. Combine the undisputed heads in a base and keep humiliation separate. This models the reported accounting dispute. -/

def total (p : Option Person) (base shame : Nat) :=
  if p=some «rabbi-yehudah-b-ilai» then base else base+shame

theorem recover (a b c d : Nat) : (total none a b = total none c d ∧ total (some «rabbi-yehudah-b-ilai») a b = total (some «rabbi-yehudah-b-ilai») c d) ↔ a=c ∧ b=d := by
  simp [total]; omega

theorem shift (a b n : Nat) (h : n≤a) : total none (a-n) (b+n) = total none a b ∧ total (some «rabbi-yehudah-b-ilai») (a-n) (b+n) + n = total (some «rabbi-yehudah-b-ilai») a b := by
  simp [total]; omega

end Talmud.CompensationLedger
