import VerifiedTalmud.Catalog

namespace Talmud.InclusiveFigs
open Catalog
set_option autoImplicit false

def extension (p : Person) (fresh : Prop) (figs grapes : Nat) :=
  p = «rava» ∧ 0 < figs ∧ fresh ∧ 0 < grapes

theorem combined (f g h : Nat) (n : Prop) :
    extension «rava» n f (g+h) ↔ extension «rava» n f g ∨ extension «rava» n f h := by
  unfold extension
  grind

theorem repeatOnly (f g : Nat) : (∃ fresh : Prop, extension «rava» fresh f g) ↔ 0 < f ∧ 0 < g := by
  simp [extension]
  exact fun _ _ => ⟨True, trivial⟩

end Talmud.InclusiveFigs
