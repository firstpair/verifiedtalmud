import VerifiedTalmud.Catalog

namespace Talmud.WorkerNotices
open Catalog
set_option autoImplicit false

def calls (p : Person) (o h : Nat) := if p=«rav» then 60*o+120*h else 0

theorem substitute (o h : Nat) : calls «rav» (o+2) h=calls «rav» o (h+1) := by
  unfold calls at *
  grind

theorem identify (o h x y : Nat) (n : o+h=x+y) : calls «rav» o h=calls «rav» x y ↔ o=x ∧ h=y := by
  unfold calls at *
  grind

end Talmud.WorkerNotices
