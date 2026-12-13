import VerifiedTalmud.Catalog

namespace Talmud.PalmBridge
open Catalog
set_option autoImplicit false

def bridge (p : Person) (u a b : Prop) := p=«rava» ∧ ((u → a ∨ b) ∧ (b → a))

theorem reply (u a b : Prop) (x : bridge «rava» u a b) (y : u) : a ∧ ¬bridge «rava» u False b := by
  unfold bridge at *
  grind

theorem contrast (u a : Prop) : (bridge «rava» u a True ∨ bridge «rava» u a False) ↔ (u → a) := by
  unfold bridge at *
  grind

end Talmud.PalmBridge
