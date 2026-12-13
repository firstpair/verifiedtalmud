import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 30b:5-7. Rabbi Yehuda qualifies the requirement by ability. Rava accepts the reading in which the Sages concede nothing.
MODEL: Count beds overturned under Rabbi Yehuda’s reading for an able mourner and Rava’s no-concession reading. Compare the intermediate proposal of one personal bed.
-/
namespace Talmud.BedReversalReports
open Catalog

def test (v : Person) (other required : Nat) := v=«rabbi-yehudah-b-ilai» ∧ required=other+1 ∨ v=«rava» ∧ required=0

theorem criterion (o y r : Nat) (h : test «rabbi-yehudah-b-ilai» o y) (k : test «rava» o r) :
    (r<1 ∧ 1<y) ↔ 0<o := by
  simp [test,«rabbi-yehudah-b-ilai»,«rava»] at * <;> grind

theorem boundary (o y r : Nat) (h : test «rabbi-yehudah-b-ilai» o y) (k : test «rava» o r) :
    (1-r=y-1) ↔ o=1 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rava»] at * <;> grind

end Talmud.BedReversalReports
