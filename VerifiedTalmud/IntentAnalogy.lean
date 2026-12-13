import VerifiedTalmud.Catalog

namespace Talmud.IntentAnalogy
open Catalog
set_option autoImplicit false

def intent (p : Person) (c i h : Prop) := p=«shmuel-(amora)» ∧ ((i → c) ∧ (h → ¬c))

theorem challenge (c i h : Prop) (x : intent «shmuel-(amora)» c i h) : ¬(i ∧ h) ∧ (i → ¬h) := by
  unfold intent at *
  grind

theorem gap (i h : Prop) : (intent «shmuel-(amora)» True i h ∨ intent «shmuel-(amora)» False i h) ↔ ¬(i ∧ h) := by
  unfold intent at *
  grind

end Talmud.IntentAnalogy
