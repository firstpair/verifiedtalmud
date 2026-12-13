import VerifiedTalmud.Catalog

namespace Talmud.GuestNotice
open Catalog
set_option autoImplicit false

def obligation (p : Person) (samePlace night : Prop) :=
  p = «rabbi-yehoshua-b-hananyah» ∧ samePlace ∧ night

theorem stay (n : Prop) :
    (∀ present : Prop, ¬obligation «rabbi-yehoshua-b-hananyah» present n) ↔ ¬n := by
  constructor
  · intro h hn
    exact h True ⟨rfl,trivial,hn⟩
  · unfold obligation
    grind

theorem combine (a b : Prop) :
    obligation «rabbi-yehoshua-b-hananyah» True (a ∨ b) ↔ obligation «rabbi-yehoshua-b-hananyah» True a ∨ obligation «rabbi-yehoshua-b-hananyah» True b := by
  simp [obligation]

end Talmud.GuestNotice
