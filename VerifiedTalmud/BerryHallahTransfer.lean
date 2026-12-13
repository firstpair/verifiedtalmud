import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:5:13. Rabbi Abba bar Cohen asks whether the single-berry obligation extends to hallah and receives a school alignment for Rabbi Yehuda.
MODEL: Assume the berry ruling and test agreement with the school on both questions. Leave the school’s hallah answer a parameter since it is not supplied here.
-/
namespace Talmud.BerryHallahTransfer
open Catalog

def test (v w : Person) (b s h : Prop) := v=«rebbi-abba-b-cohen» ∧ w=«rabbi-yehudah-b-ilai» ∧ (b ∧ (s ↔ h))

theorem criterion (s h : Prop) :
    test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True s h ∧ ¬test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True s (¬h) ↔ (s ↔ h) := by
  simp [test,«rebbi-abba-b-cohen»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (h : Prop) :
    (test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True True h ∨ test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True False h) ∧ ¬(test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True True h ∧ test «rebbi-abba-b-cohen» «rabbi-yehudah-b-ilai» True False h) := by
  simp [test,«rebbi-abba-b-cohen»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BerryHallahTransfer
