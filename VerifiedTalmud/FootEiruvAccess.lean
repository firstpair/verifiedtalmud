import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 47a:7-8. Rabbi Meir limits the foot arrangement to a pauper while Rabbi Yehuda extends it to the wealthy and treats bread as a convenience.
MODEL: Assume a valid bread option whenever available. p marks poverty, f the ability to go in person and b usable bread.
-/
namespace Talmud.FootEiruvAccess
open Catalog

def test (v : Person) (p f b : Prop) := (v=«rabbi-meir» ∧ (b ∨ p ∧ f)) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (b ∨ f))

theorem criterion (p f b : Prop) :
    test «rabbi-yehudah-b-ilai» p f b ∧ ¬test «rabbi-meir» p f b ↔ ¬p ∧ f ∧ ¬b := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p f : Prop) :
    (test «rabbi-meir» p f True ∧ ¬test «rabbi-meir» p f False) ∧ (test «rabbi-yehudah-b-ilai» p f True ∧ ¬test «rabbi-yehudah-b-ilai» p f False) ↔ ¬f := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.FootEiruvAccess
