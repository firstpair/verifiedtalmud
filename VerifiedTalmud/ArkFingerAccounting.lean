import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 14a:12. Judah’s length and width accounting. The printed wall figures in :13 conflict with the aggregate deduction.
MODEL: One handbreadth is four fingers as implied in :12. Use half-fingers to permit the printed fractional wall thickness.
-/
namespace Talmud.ArkFingerAccounting
open Catalog

def balance (v : Person) (left right spare : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ 48+left+right+spare=60

theorem uniformWalls (w : Nat) (h : 96+w+w=100) :
    balance «rabbi-yehudah-b-ilai» w w 8 ∧ w=2 := by
  simp [balance]; omega

theorem literal (s : Nat) :
    balance «rabbi-yehudah-b-ilai» 3 3 s ↔ s=6 := by
  simp [balance]; omega

theorem inconsistent :
    ¬balance «rabbi-yehudah-b-ilai» 3 3 8 := by
  rw [literal]; decide

end Talmud.ArkFingerAccounting
