import VerifiedTalmud.Catalog

namespace Talmud.ShipAndCourtyard
open Catalog
set_option autoImplicit false

def challenge (p : Person) (a g n c : Prop) := p=«ulla» ∧ ((a → n) ∧ (g → a ∨ c))

theorem remote (a g n c : Prop) (h : challenge «ulla» a g n c) (k : g) (l : ¬n) : c ∧ ¬a := by
  unfold challenge at *
  grind

theorem required (a g n c : Prop) (h : challenge «ulla» a g n c) (k : ¬c) : (g → n ∧ a) ∧ (¬n → ¬g ∧ ¬a) := by
  unfold challenge at *
  grind

end Talmud.ShipAndCourtyard
