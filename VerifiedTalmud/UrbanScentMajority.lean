import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 53a:31. Rabbi Yose rejects reliance even on a Jewish majority for the scent blessing.
MODEL: Hold the concern about nonfragrance purposes fixed when present. Compare strict local majority with the added filter. Exclude ties from deciding the underlying question.
-/
namespace Talmud.UrbanScentMajority
open Catalog

def test (v : Person) (c : Prop) (j g : Nat) := v=«rabbi-yose-b-chalafta» ∧ (g<j ∧ ¬c)

theorem criterion (c : Prop) (j g : Nat) :
    test «rabbi-yose-b-chalafta» False j g ∧ ¬test «rabbi-yose-b-chalafta» c j g ↔ g<j ∧ c := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (j g k : Nat) (h : test «rabbi-yose-b-chalafta» c j g) :
    test «rabbi-yose-b-chalafta» c j (g+k) ↔ k<j-g := by
  simp [test] at * <;> grind

end Talmud.UrbanScentMajority
