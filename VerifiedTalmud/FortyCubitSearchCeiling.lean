import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:3:8. The report of Yose in the name of Miasha bar Jeremiah sets a forty-cubit ceiling amid differing ten and twenty cubit sequences.
MODEL: Model only the reported ceiling with additive stretches of twenty and ten cubits. Assume nonoverlap for this arithmetic, without prescribing a search route. No secure catalog match for this patronymic.
-/
namespace Talmud.FortyCubitSearchCeiling
open Catalog

def test (a b : Nat) := 20*a+10*b≤40

theorem criterion (a b : Nat) :
    (test a b ↔ 2*a+b≤4) ∧ (test (a+1) b ↔ test a (b+2)) := by
  simp [test] at * <;> omega

theorem boundary (a b : Nat) (h : test a b) :
    (¬test a (b+1) ↔ 2*a+b=4) ∧ (a=2 → b=0) := by
  simp [test] at * <;> omega

end Talmud.FortyCubitSearchCeiling
