import VerifiedTalmud.Catalog
/-! 7b:6–8. Model the two episodes in Elazar’s reading of Leah’s words. Resentment and rescue are narrative details in these cases, not general rules about birthrights. -/
namespace Talmud.BirthrightContrast
open Catalog

def episode (speaker elder other : Person) (sold resented rescued : Prop) :=
  speaker = «leah» ∧ ((elder = «esau» ∧ other = «jacob» ∧ sold ∧ resented) ∨
  (elder = «reuben» ∧ other = «joseph» ∧ ¬ sold ∧ ¬ resented ∧ rescued))

theorem rescue {p q : Person} {s r t : Prop} (h : episode «leah» p q s r t) (no : ¬ r) :
    p = «reuben» ∧ q = «joseph» ∧ ¬ s ∧ t := by
  unfold episode at h
  grind

theorem sale {p q : Person} {s r t : Prop} (h : episode «leah» p q s r t) (yes : s) :
    p = «esau» ∧ q = «jacob» ∧ r := by
  unfold episode at h
  grind

theorem counterexample : ∃ s r t : Prop, episode «leah» «reuben» «joseph» s r t ∧ (¬ s ∧ ¬ r) := by
  exact ⟨False,False,True,⟨rfl,Or.inr ⟨rfl,rfl,id,id,trivial⟩⟩,id,id⟩

end Talmud.BirthrightContrast
