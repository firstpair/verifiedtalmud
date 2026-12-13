import VerifiedTalmud.Catalog

namespace Talmud.OnePetition
open Catalog
set_option autoImplicit false

def landscape (p : Person) (food alive : Prop) :=
  p = «rabbi-shmuel-b-nahmani» ∧ (food → alive)

theorem one (f a : Prop) (h : landscape «rabbi-shmuel-b-nahmani» f a) :
    f ↔ f ∧ a := by
  unfold landscape at *
  grind

theorem noReverse : ∃ f a : Prop, landscape «rabbi-shmuel-b-nahmani» f a ∧ a ∧ ¬f := by
  exact ⟨False,True,by simp [landscape]⟩

end Talmud.OnePetition
