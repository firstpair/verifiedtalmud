import VerifiedTalmud.Catalog

namespace Talmud.ReservePair
open Catalog

/- SOURCE: Pesachim 97b:1–2.
MODELING: Oshaya’s precautionary pairs leave one animal grazing per satisfied obligation. Count completed independent pairs only. Do not extend this destination to the parallel Passover case. -/

def remaining (p : Person) (pairs : Nat) := if p=«rabbi-oshaya» then 2*pairs-pairs else 0

theorem equal (n : Nat) : remaining «rabbi-oshaya» n=n := by
  simp [remaining] <;> omega

theorem total (n m : Nat) (h : remaining «rabbi-oshaya» n=m) : 2*n=2*m := by
  rw [equal] at h; omega

end Talmud.ReservePair
