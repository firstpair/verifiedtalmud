import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 30b:12-13. Rabbi Yohanan already endorses Rabbi Shimon Shezuri concerning a dangerously ill person and the returned tithe of demai.
MODEL: Formalize the challenge to identifying another report with the latter case. Expect joint citation only when the statements coincide and reporting is complete. Silence alone is not a refutation.
-/
namespace Talmud.DemaiCitationChallenge
open Catalog

def test (v w : Person) (s c j : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-shezuri» ∧ (s ∧ c → j)

theorem criterion (s c j : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-shezuri» s c j) (q : ¬j) :
    (s → ¬c) ∧ (c → ¬s) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-shezuri»] at * <;> grind

theorem boundary (s c j : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-shezuri» s c j) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-shezuri» s c (¬j) ↔ ¬s ∨ ¬c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-shezuri»] at * <;> grind

end Talmud.DemaiCitationChallenge
