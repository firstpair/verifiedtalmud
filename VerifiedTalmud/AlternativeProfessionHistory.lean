import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:18. The two explanations of Rabbi Yehuda’s qualification differ over a previously established trade.
MODEL: Consider the trader described before the final question of governmental compulsion. Let h be prior regular employment, o another current occupation and r the restrictive account. Test acceptability in the cited comparison.
-/
namespace Talmud.AlternativeProfessionHistory
open Catalog

def test (v : Person) (h o r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (o ∨ (h ∧ ¬r))

theorem criterion (h o : Prop) :
    test «rabbi-yehudah-b-ilai» h o False ∧ ¬test «rabbi-yehudah-b-ilai» h o True ↔ h ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (o r : Prop) :
    (test «rabbi-yehudah-b-ilai» True o r ↔ test «rabbi-yehudah-b-ilai» False o r) ↔ o ∨ r := by
  simp [test] at * <;> grind

end Talmud.AlternativeProfessionHistory
