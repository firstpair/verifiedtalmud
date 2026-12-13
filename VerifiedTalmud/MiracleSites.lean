import VerifiedTalmud.Catalog

namespace Talmud.MiracleSites
open Catalog
set_option autoImplicit false

def bless (p : Person) (c i : Prop) := p=«rava» ∧ (c ∨ i)

theorem personal (c : Prop) : bless «rava» c True ∧ ¬bless «rava» c False ↔ ¬c := by
  unfold bless at *
  grind

theorem universal (c : Prop) : (∀ i, bless «rava» c i) ↔ c := by
  unfold bless
  constructor
  · intro h
    specialize h False
    grind
  · grind

end Talmud.MiracleSites
