import VerifiedTalmud.Catalog

namespace Talmud.ShelfAlternatives
open Catalog
set_option autoImplicit false

def forced (speaker : Person) (fall carried : Prop) :=
  speaker = «rabbi-elazar-b-pedat» ∧ (fall ∨ carried) ∧ ¬carried

theorem guarantee (f c : Prop) (h : forced «rabbi-elazar-b-pedat» f c)
    (contact : Prop) (ifFall : f → contact) : contact := by
  unfold forced at h
  grind

theorem possible (slope : Prop) (hs : slope) :
    ∃ fall carried contact : Prop, slope ∧ (fall ∨ carried) ∧
    (fall → contact) ∧ ¬contact ∧ ¬forced «rabbi-elazar-b-pedat» fall carried := by
  exact ⟨False,True,False,by simp [forced,hs]⟩

end Talmud.ShelfAlternatives
