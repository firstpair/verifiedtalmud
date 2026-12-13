import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:5. Rabbi Yirmeyah extends the mutual permission to an Israelite disqualified on bodily grounds. Rabbi Yose proposes a family restriction.
MODEL: Keep the other party’s family status fixed. Compare the broad application with the stated restriction without identifying the amora Yose further.
-/
namespace Talmud.FamilyOnlyException
open Catalog

def test (v : Person) (narrow family body : Prop) := v=«rabbi-yirmeyah» ∧ (family ∨ body) ∧ (narrow → family)

theorem criterion (f b : Prop) :
    test «rabbi-yirmeyah» False f b ∧ ¬test «rabbi-yirmeyah» True f b ↔ b ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) :
    (∀ b : Prop, test «rabbi-yirmeyah» False f b ↔ test «rabbi-yirmeyah» True f b) ↔ f := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h b
    simp [test,h]

end Talmud.FamilyOnlyException
