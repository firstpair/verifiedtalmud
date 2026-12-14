import VerifiedTalmud.Catalog

namespace Talmud.PluralLament
open Catalog
set_option autoImplicit false

def inclusive (p : Person) (s d : Prop) := p=«jeremiah» ∧ (s ∧ d)

theorem difference (s d : Prop) (x : inclusive «jeremiah» s d) : ¬(s ∧ ¬d) ∧ (s ↔ d) := by
  unfold inclusive at *
  grind

theorem singular : ¬(∀ s d : Prop, s → inclusive «jeremiah» s d) := by
 intro h
 have t := h True False trivial
 simp [inclusive] at t

end Talmud.PluralLament
