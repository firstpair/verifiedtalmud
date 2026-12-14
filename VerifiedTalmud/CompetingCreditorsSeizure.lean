import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 11b:10-12. Rav Huna includes detrimental seizure while Rabbi Yohanan denies acquisition when others are harmed.
MODEL: For a fixed otherwise qualified seizure, model harm as leaving less than competing claims from a previously sufficient fund.
-/
namespace Talmud.CompetingCreditorsSeizure
open Catalog

def test (v : Person) (f c x : Nat) := c≤f ∧ x≤f ∧ (v=«rav-huna» ∨ v=«rabbi-yochanan-b-napacha» ∧ c≤f-x)

theorem criterion (f c x : Nat) (q : test «rav-huna» f c x) :
    ¬test «rabbi-yochanan-b-napacha» f c x ↔ f<c+x := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f c x d : Nat) (q : test «rav-huna» f c x) :
    test «rabbi-yochanan-b-napacha» (f+d) c x ↔ c+x-f≤d := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CompetingCreditorsSeizure
