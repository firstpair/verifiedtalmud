import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:6:1. Judah wants replacement after part-payment. Yose requires a receipt. Rav and Samuel dispute retention of the original date in §4.
MODEL: Compute face exposure and the possible interval lost by redating independently.
-/
namespace Talmud.ReceiptExposure
open Catalog

def face (v : Person) (n paid : Nat) (kept : Bool) :=
  if v=«rabbi-yehudah-b-ilai» ∨ kept then n-paid else n

theorem exactRisk (n p : Nat) (h : p≤n) :
    face «rabbi-yose-b-chalafta» n p false - face «rabbi-yehudah-b-ilai» n p false = p := by
  simp [face,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]; omega

def protectedAt (v : Person) (original later t : Nat) :=
  (if v=«rav» then original else later) ≤ t

theorem dateRisk (a b t : Nat) :
    (protectedAt «rav» a b t ∧ ¬protectedAt «shmuel-(amora)» a b t) ↔
    a≤t ∧ t<b := by
  simp [protectedAt,«rav»,«shmuel-(amora)»]

end Talmud.ReceiptExposure
