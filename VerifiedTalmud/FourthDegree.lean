import VerifiedTalmud.Catalog

namespace Talmud.FourthDegree
open Catalog
set_option autoImplicit false

/-- Range over the two cases compared by Yose. True indexes the third degree,
false the one still lacking atonement. Predicates record disqualification. -/
def observations (p : Person) (teruma sacred : Bool → Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ ¬teruma false ∧ sacred false ∧ teruma true

def comparison (teruma sacred : Bool → Prop) :=
  ∀ i j, (teruma i → teruma j) → sacred i → sacred j

theorem infer (t s : Bool → Prop) (h : observations «rabbi-yose-b-chalafta» t s) :
    comparison t s ↔ s true := by
  constructor
  · intro c
    exact c false true (fun _ => h.2.2.2) h.2.2.1
  · intro z i j _ _
    cases j
    · exact h.2.2.1
    · exact z

theorem necessity (t : Bool → Prop) (weak : ¬t false) (strong : t true) :
    ∃ s₁ s₂ : Bool → Prop, observations «rabbi-yose-b-chalafta» t s₁ ∧ observations «rabbi-yose-b-chalafta» t s₂ ∧
      comparison t s₁ ∧ ¬comparison t s₂ := by
  let s₁ : Bool → Prop := fun _ => True
  let s₂ : Bool → Prop := fun b => b = false
  have h₁ : observations «rabbi-yose-b-chalafta» t s₁ := ⟨rfl,weak,trivial,strong⟩
  have h₂ : observations «rabbi-yose-b-chalafta» t s₂ := ⟨rfl,weak,rfl,strong⟩
  exact ⟨s₁,s₂,h₁,h₂,(infer t s₁ h₁).mpr trivial,fun c => Bool.noConfusion ((infer t s₂ h₂).mp c)⟩

end Talmud.FourthDegree
