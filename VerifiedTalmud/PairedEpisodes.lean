import VerifiedTalmud.Catalog

namespace Talmud.PairedEpisodes
open Catalog
set_option autoImplicit false

/- The joint reading assigns two distinct incidents to the reports. -/
def paired (first second : Person) (fly hair : Nat) (offended : Nat → Prop) :=
  first = «rabbi-aviyatar» ∧ second = «rabbi-yonatan» ∧ ¬offended fly ∧ offended hair

theorem possible (x y : Nat) :
    (∃ f, paired «rabbi-aviyatar» «rabbi-yonatan» x y f) ↔ x ≠ y := by
  constructor
  · rintro ⟨f,_,_,a,b⟩ rfl
    exact a b
  · intro h
    exact ⟨fun t => t = y,rfl,rfl,h,rfl⟩

theorem single_reaction (x y : Nat) :
    ¬∃ p, paired «rabbi-aviyatar» «rabbi-yonatan» x y (fun _ => p) := by
  rintro ⟨p,_,_,a,b⟩
  exact a b

end Talmud.PairedEpisodes
