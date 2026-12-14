import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 22a:24. Rabbi Yehuda proposes paired side posts or paired beams across the two houses.
MODEL: Use one installation per side, positive for post and negative for beam. Compare the listed arrangements without extending them to a mixed installation.
-/
namespace Talmud.CrossStreetPairing
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (a ∧ b ∨ ¬a ∧ ¬b)

theorem criterion (a b : Prop) :
    test «rabbi-yehudah-b-ilai» a b ↔ ¬test «rabbi-yehudah-b-ilai» (¬a) b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (q : test «rabbi-yehudah-b-ilai» a b) :
    test «rabbi-yehudah-b-ilai» (¬a) (¬b) ∧ ¬test «rabbi-yehudah-b-ilai» a (¬b) := by
  simp [test] at * <;> grind

end Talmud.CrossStreetPairing
