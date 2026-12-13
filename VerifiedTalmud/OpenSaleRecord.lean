import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 11:3:2. Yose’s unallocated writing allows a later choice between maintenance and ketubah. Judah specifies the purpose.
MODEL: Count exposure to two competing loan scenarios, each favoring a different designation.
-/
namespace Talmud.OpenSaleRecord
open Catalog

def misses (v : Person) (fixedKetubah : Bool) (witness written : Nat) :=
  if v=«rabbi-yose-b-chalafta» then 0 else if fixedKetubah then witness else written

theorem either (a b : Nat) :
    (∀ k, misses «rabbi-yose-b-chalafta» k a b < misses «rabbi-yehudah-b-ilai» k a b)
    ↔ 0<a ∧ 0<b := by
  simp [Bool.forall_bool, misses,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]; grind

theorem best (a b : Nat) :
    min (misses «rabbi-yehudah-b-ilai» true a b) (misses «rabbi-yehudah-b-ilai» false a b) =
    min a b := by
  simp [misses,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]

end Talmud.OpenSaleRecord
