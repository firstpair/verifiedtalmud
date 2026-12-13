import VerifiedTalmud.Catalog

namespace Talmud.HolyIntention
open Catalog
set_option autoImplicit false

def possible (p : Person) (neutral secular valid accepted : Prop) :=
  p = «abaye» ∧ (neutral → valid ∧ accepted) ∧
  (secular → valid ∧ ¬accepted)

theorem consistent (n s : Prop) :
    (∃ v a : Prop, possible «abaye» n s v a) ↔ ¬(n ∧ s) := by
  constructor
  · rintro ⟨v,a,_,x,y⟩ ⟨h,k⟩
    exact (y k).2 (x h).2
  · intro h
    exact ⟨True,n,rfl,fun u => ⟨trivial,u⟩,fun u => ⟨trivial,fun k => h ⟨k,u⟩⟩⟩

theorem counterexample : ∃ v a : Prop, possible «abaye» False True v a ∧ v ∧ ¬a := by
  exact ⟨True,False,by simp [possible]⟩

end Talmud.HolyIntention
