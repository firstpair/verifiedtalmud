import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:5:6. Rabbi Yose ben Kipper claims that support from Rabbi Dostai would have prevented any recovery by the claimants.
MODEL: Model Yose’s counterfactual as a constraint on hypothetical outcomes. Failure of solidarity by itself predicts no particular amount recovered.
-/
namespace Talmud.CollectionSolidarity
open Catalog

def test (v w : Person) (s : Prop) (r : Nat) := v=«rabbi-yose-b-kippar» ∧ w=«rabbi-dostai-b-r-yannai» ∧ (s → r=0)

theorem criterion (r s : Nat) (h : 0<r+s) :
    ¬test «rabbi-yose-b-kippar» «rabbi-dostai-b-r-yannai» True (r+s) ∧ test «rabbi-yose-b-kippar» «rabbi-dostai-b-r-yannai» False (r+s) := by
  simp [test,«rabbi-yose-b-kippar»,«rabbi-dostai-b-r-yannai»] at * <;> grind

theorem boundary (r : Nat) :
    (∀ s : Prop, test «rabbi-yose-b-kippar» «rabbi-dostai-b-r-yannai» s r) ↔ r=0 := by
  constructor
  · intro h
    exact (h True).2.2 trivial
  · intro q s
    exact ⟨rfl,rfl,fun _ => q⟩

end Talmud.CollectionSolidarity
