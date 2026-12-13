import VerifiedTalmud.Catalog
/-! 145a:9. DISPUTE Model the talent in the English witness as six thousand dinars. Count the betrothal money still held plus the eventual payment. -/
namespace Talmud.TalentReturn
open Catalog

def retained (p : Person) (widow : Bool) :=
  (if widow then 100 else 200) + if p = «rabbi-meir» then 6000 else 0

theorem difference (w : Bool) : retained «rabbi-meir» w = retained «rabbi-yehudah-b-ilai» w + 6000 := by
  cases w <;> decide

theorem identify (x y : Bool) : retained «rabbi-yehudah-b-ilai» x < retained «rabbi-meir» y := by
  cases x <;> cases y <;> decide

theorem returned (w : Bool) :
    retained «rabbi-yehudah-b-ilai» w + (if w then 5900 else 5800) = 6000 := by cases w <;> decide

end Talmud.TalentReturn
