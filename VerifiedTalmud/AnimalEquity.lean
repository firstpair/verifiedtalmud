import VerifiedTalmud.Catalog

namespace Talmud.AnimalEquity
open Catalog
set_option autoImplicit false

def benefit (sale dogs : Prop) := sale ∨ dogs

def feed (p : Person) (pure : Prop) := p = «rabbi-eliezer-b-hyrcanus» ∧ ¬pure

theorem challenge (pure sale dogs : Prop) :
    feed «rabbi-eliezer-b-hyrcanus» pure ∧ benefit sale dogs ↔ ¬pure ∧ (sale ∨ dogs) := by
  simp [feed,benefit]

theorem defense (sale dogs : Prop) :
    (∀ pure : Prop, feed «rabbi-eliezer-b-hyrcanus» pure → ¬benefit sale dogs) ↔ ¬sale ∧ ¬dogs := by
  constructor
  · intro h
    have g := h False ⟨rfl,id⟩
    exact ⟨fun a => g (.inl a),fun a => g (.inr a)⟩
  · unfold benefit
    grind

end Talmud.AnimalEquity
