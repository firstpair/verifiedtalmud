import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 2:5:6. Yannai permits return in the waiting case and the verse distinguishes a husband from a levir.
MODEL: Test only exclusion by the marital condition, assuming the other relevant facts. Contrast a hypothetical extension to the waiting case.
-/
namespace Talmud.LevirScopeException
open Catalog

def test (v : Person) (extend husband levir : Prop) := v=«rabbi-yannai» ∧ ¬(husband ∨ extend ∧ levir)

theorem criterion (h l : Prop) :
    test «rabbi-yannai» False h l ∧ ¬test «rabbi-yannai» True h l ↔ ¬h ∧ l := by
  simp [test] at * <;> grind

theorem boundary (e l : Prop) :
    test «rabbi-yannai» e False l ∧ ¬test «rabbi-yannai» e True l ↔ ¬(e ∧ l) := by
  simp [test] at * <;> grind

end Talmud.LevirScopeException
