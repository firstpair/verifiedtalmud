import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:2:2. Rabbi Yohanan invokes Rabbi Yehuda’s Reqam boundary yet maintains the Babylonian requirement even on the contrary view of Reqam.
MODEL: Treat Reqam and Babylon as separate cases. Flag y accepts Rabbi Yehuda’s inclusion of Reqam, with required declarations r and b respectively. Compare only the initial analysis.
-/
namespace Talmud.ReqamDisagreementReach
open Catalog

def test (v w : Person) (y r b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((y ↔ r) ∧ b)

theorem criterion (y r b : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» y r b) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» (¬y) (¬r) b ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» (¬y) (¬r) (¬b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (r b : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True r b ∨ test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» False r b) ↔ b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ReqamDisagreementReach
