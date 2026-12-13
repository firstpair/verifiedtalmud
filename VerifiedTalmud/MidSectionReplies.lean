import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:1:19. The final inference distinguishes Rabbi Meir’s midsection response from Rabbi Yehuda’s permission to answer for respect.
MODEL: Follow the concluding argument despite parenthetical wording. Distinguish fear, respect and responding rather than initiating.
-/
namespace Talmud.MidSectionReplies
open Catalog

def test (v : Person) (f r s : Prop) := v=«rabbi-meir» ∧ f ∨ v=«rabbi-yehudah-b-ilai» ∧ (f ∨ r ∧ s)

theorem criterion (f r s : Prop) :
    test «rabbi-yehudah-b-ilai» f r s ∧ ¬test «rabbi-meir» f r s ↔ ¬f ∧ r ∧ s := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f r s : Prop) (_h : test «rabbi-yehudah-b-ilai» f r s) :
    test «rabbi-meir» f r s ↔ test «rabbi-yehudah-b-ilai» f r False := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.MidSectionReplies
