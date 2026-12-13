import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 99b:5-6. The cited baraita opposes a nine-hour cutoff to eating until dark. Mar Zutra challenges this recension.
MODEL: Conditional on this wording. Model the eve of Shabbat, counting elapsed whole hours with darkness later than nine.
-/
namespace Talmud.NinthHourReport
open Catalog

def test (v : Person) (dark time : Nat) := time<(if v=«rabbi-yehudah-b-ilai» then 9 else dark)

theorem edge (d t : Nat) :
    (test «rabbi-yose-b-chalafta» d t ∧ ¬test «rabbi-yehudah-b-ilai» d t) ↔ 9≤t ∧ t<d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem length (d k : Nat) (h : d>9) :
    (test «rabbi-yose-b-chalafta» d (9+k) ∧ ¬test «rabbi-yehudah-b-ilai» d (9+k)) ↔ k<d-9 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.NinthHourReport
