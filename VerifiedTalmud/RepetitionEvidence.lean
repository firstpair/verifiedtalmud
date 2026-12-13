import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 18b:16-19. Rabbi Yehuda accepts Neḥunya’s report of repetition for two husbands. The Sages reject repetition in the quoted formulation.
MODEL: Test the existential force of the report, without inferring that every two-husband case qualifies or filling in the later distinctions.
-/
namespace Talmud.RepetitionEvidence
open Catalog

def test (v : Person) (one two : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ two ∧ ¬one) ∨ (v=«rabbi-nehunya-the-well-digger» ∧ (one ∨ two))

theorem support (x y : Prop) (h : test «rabbi-yehudah-b-ilai» x y) :
    test «rabbi-nehunya-the-well-digger» x y ∧ ¬x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehunya-the-well-digger»] at * <;> grind

theorem reverse (x y : Prop) :
    (test «rabbi-nehunya-the-well-digger» x y ∧ ¬test «rabbi-yehudah-b-ilai» x y) ↔ x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehunya-the-well-digger»] at * <;> grind

end Talmud.RepetitionEvidence
