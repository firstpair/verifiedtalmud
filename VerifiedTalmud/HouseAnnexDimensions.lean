import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 4:1:2. Rabbi Nahum reports a dimensional and enclosure qualification in Rabbi Hiyya bar Abba’s name, which Rabbi Zeira questions.
MODEL: Read four by four cubits and ten handbreadths as minimum dimensions. Use r and e for roofing and the separate מגופף condition, leaving its architectural meaning open.
-/
namespace Talmud.HouseAnnexDimensions
open Catalog

def test (v w : Person) (r e : Prop) (x y h : Nat) := v=«rebbi-nahum» ∧ w=«rabbi-chiyya-b-abba» ∧ (r ∧ e ∧ 4≤x ∧ 4≤y ∧ 10≤h)

theorem criterion (r e : Prop) (x y h : Nat) (q : test «rebbi-nahum» «rabbi-chiyya-b-abba» r e x y h) :
    test «rebbi-nahum» «rabbi-chiyya-b-abba» r e y x h ∧ 8≤x+y := by
  simp [test,«rebbi-nahum»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (r e : Prop) (x y h : Nat) (q : test «rebbi-nahum» «rabbi-chiyya-b-abba» r e x y h) (k : x+y=8) :
    x=4 ∧ y=4 ∧ ¬test «rebbi-nahum» «rabbi-chiyya-b-abba» r e (x+1) (y-1) h := by
  simp [test,«rebbi-nahum»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.HouseAnnexDimensions
