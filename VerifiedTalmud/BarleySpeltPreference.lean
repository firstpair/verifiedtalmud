import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:25. Rabbi Zeira links the barley preference to Rabbi Yehuda’s seven-species rule despite superior spelt.
MODEL: Compare priority from inclusion with quality alone when exactly one candidate is among the seven.
-/
namespace Talmud.BarleySpeltPreference
open Catalog

def test (v w : Person) (q b : Prop) := v=«rav-zera» ∧ w=«rabbi-yehudah-b-ilai» ∧ (b ∨ ¬b ∧ q)

theorem criterion (q b : Prop) :
    test «rav-zera» «rabbi-yehudah-b-ilai» q b ∧ ¬q ↔ b ∧ ¬q := by
  simp [test,«rav-zera»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (q b : Prop) :
    test «rav-zera» «rabbi-yehudah-b-ilai» q b ∧ test «rav-zera» «rabbi-yehudah-b-ilai» (¬q) b ↔ b := by
  simp [test,«rav-zera»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BarleySpeltPreference
