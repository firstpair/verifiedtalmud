import VerifiedTalmud.Catalog

namespace Talmud.HerdPresence
open Catalog
set_option autoImplicit false

def concern (p : Person) (h a m : Prop) := p=«rabbi-yirmeyah» ∧ ((h → ¬a) ∧ (m → a))

theorem watch (h a m : Prop) (x : concern «rabbi-yirmeyah» h a m) : (h → ¬m) ∧ (m → ¬h) := by
  unfold concern at *
  grind

theorem absence (h m : Prop) : (concern «rabbi-yirmeyah» h False m ∨ concern «rabbi-yirmeyah» h True m) ↔ ¬(h ∧ m) := by
  unfold concern at *
  grind

end Talmud.HerdPresence
