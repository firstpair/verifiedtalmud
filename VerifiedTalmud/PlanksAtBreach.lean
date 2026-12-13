import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 9:4:2. Rav requires two planks and Zeira’s report carries either plank standard across cases.
MODEL: Compare both alternatives in Zeira’s report with Rav’s specific standard for a courtyard, using whole planks in the two settings. Do not impute a choice to Zeira.
-/
namespace Talmud.PlanksAtBreach
open Catalog

def test (v : Person) (n a b : Nat) := v=«rav» ∧ 2≤a ∨ v=«rav-zera» ∧ (n=1 ∨ n=2) ∧ n≤a ∧ n≤b

theorem criterion (a b : Nat) :
    test «rav-zera» 1 a b ∧ ¬test «rav-zera» 2 a b ↔ min a b=1 := by
  simp [test,«rav»,«rav-zera»] at * <;> omega

theorem boundary (a b : Nat) :
    test «rav-zera» 2 a b ↔ test «rav» 2 a b ∧ test «rav» 2 b a := by
  simp [test,«rav»,«rav-zera»] at * <;> grind

end Talmud.PlanksAtBreach
