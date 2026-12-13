import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:4:11. A rule transmitted by Rabbi Zeira is challenged by Rabbi Hiyya’s teaching involving an intervening change of age.
MODEL: Compare the timing of the age condition only. Use ordered times for the event, later proceeding and end of the relevant age category. Leave substantive sanctions outside the model.
-/
namespace Talmud.AgeAtJudgmentChallenge
open Catalog

def test (v : Person) (a b t : Nat) := a≤b ∧ (v=«rav-zera» ∧ b<t ∨ v=«rabbi-chiyya» ∧ a<t)

theorem criterion (a b t : Nat) :
    test «rabbi-chiyya» a b t ∧ ¬test «rav-zera» a b t ↔ a<t ∧ t≤b := by
  simp [test,«rav-zera»,«rabbi-chiyya»] at * <;> grind

theorem boundary (a b t : Nat) (q : test «rav-zera» a b t) :
    test «rabbi-chiyya» a b t ∧ b-a<t-a := by
  simp [test,«rav-zera»,«rabbi-chiyya»] at * <;> grind

end Talmud.AgeAtJudgmentChallenge
