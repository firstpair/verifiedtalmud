import VerifiedTalmud.Catalog

namespace Talmud.AliyyaEvidence
open Catalog
set_option autoImplicit false

def sustain (p : Person) (d m : Prop) := p=«shmuel-(amora)» ∧ (d ∨ m)

theorem dowry (d m : Prop) (h : sustain «shmuel-(amora)» d m) : (¬m → d) ∧ (¬d → m) ∧ sustain «shmuel-(amora)» d True := by
  unfold sustain at *
  grind

theorem countermodel (m : Prop) (x : sustain «shmuel-(amora)» False m) (f : Prop → Prop) (a : f (sustain «shmuel-(amora)» False m) ↔ m) : ¬(f (sustain «shmuel-(amora)» True False) ↔ False) := by
  unfold sustain at *
  grind

end Talmud.AliyyaEvidence
