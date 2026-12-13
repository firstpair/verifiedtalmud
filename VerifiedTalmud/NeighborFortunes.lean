import VerifiedTalmud.Catalog

namespace Talmud.NeighborFortunes
open Catalog
set_option autoImplicit false

def neighbors (p : Person) (b c g : Prop) := p=«rebbi-jeremiah-b-eleazar» ∧ (c ∧ (g ↔ ¬b))

theorem contrast (c x d y : Prop) (h : neighbors «rebbi-jeremiah-b-eleazar» True c x) (k : neighbors «rebbi-jeremiah-b-eleazar» False d y) : (c ↔ d) ∧ (x ↔ ¬y) := by
  unfold neighbors at *
  grind

theorem insufficient : ¬∃ f : Prop → Prop, ∀ b c g : Prop, neighbors «rebbi-jeremiah-b-eleazar» b c g → (f c ↔ g) := by
  rintro ⟨f,h⟩
  have a := h True True False (by simp [neighbors])
  have b := h False True True (by simp [neighbors])
  grind

end Talmud.NeighborFortunes
