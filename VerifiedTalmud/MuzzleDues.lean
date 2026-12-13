import VerifiedTalmud.Catalog

namespace Talmud.MuzzleDues
open Catalog
set_option autoImplicit false

def claims (p : Person) (t f a b : Prop) := p=«rabbi-meir» ∧ ((t → a ∧ b) ∧ (f → a ∧ b))

theorem joint (t f a b : Prop) (x : claims «rabbi-meir» t f a b) (h : t ∨ f) : ¬(a → ¬b) ∧ ¬(b → ¬a) := by
  unfold claims at *
  grind

theorem necessary (t f : Prop) : (∃ a b : Prop, claims «rabbi-meir» t f a b ∧ ¬(a ∧ b)) ↔ ¬t ∧ ¬f := by
  constructor
  · rintro ⟨a,b,x,h⟩
    unfold claims at x
    grind
  · intro k
    exact ⟨False,False,by unfold claims <;> grind⟩

end Talmud.MuzzleDues
