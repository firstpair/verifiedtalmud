import VerifiedTalmud.Catalog

namespace Talmud.BalconyRights
open Catalog
set_option autoImplicit false

def restore (p : Person) (a b : Prop) := p=«rav-huna» ∧ a ∧ ¬b

theorem dispute (a b : Prop) : (restore «rav-huna» a False ∧ ¬restore «rav-huna» a b) ↔ a ∧ b := by
  unfold restore at *
  grind

theorem counterexample (a : Prop) (x : a) : ∃ b : Prop, restore «rav-huna» a (¬b) ∧ ¬restore «rav-huna» a b := by
  exact ⟨True,⟨rfl,x,by simp⟩,fun h => h.2.2 trivial⟩

end Talmud.BalconyRights
