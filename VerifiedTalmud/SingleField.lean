import VerifiedTalmud.Catalog

namespace Talmud.SingleField
open Catalog
set_option autoImplicit false

/- Existence in each sort is weaker than one event exhibiting all three.
   True in a coordinate means a single source of merit in that category. -/
def testimony (via : Person) (R : Bool → Bool → Bool → Prop) :=
  via = «rebbi-helbo-pappos» ∧
    (∃ g f, R true g f) ∧ (∃ p f, R p true f) ∧ (∃ p g, R p g true)

theorem separate :
    ∃ R, testimony «rebbi-helbo-pappos» R ∧ ¬R true true true := by
  refine ⟨fun p g f => ¬(p = true ∧ g = true ∧ f = true),?_,by simp⟩
  exact ⟨rfl,⟨false,false,by simp⟩,⟨false,false,by simp⟩,⟨false,false,by simp⟩⟩

theorem combine (R : Bool → Bool → Bool → Prop)
    (h : testimony «rebbi-helbo-pappos» R)
    (closure : ∀ p g f p' g' f', R p g f → R p' g' f' →
      R (p || p') (g || g') (f || f')) : R true true true := by
  obtain ⟨_,⟨g,f,a⟩,⟨p,j,b⟩,⟨k,l,c⟩⟩ := h
  have t := closure _ _ _ _ _ _ (closure _ _ _ _ _ _ a b) c
  simpa using t

end Talmud.SingleField
