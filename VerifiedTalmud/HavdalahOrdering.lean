import VerifiedTalmud.Catalog

namespace Talmud.HavdalahOrdering
open Catalog
set_option autoImplicit false

def after (p : Person) (h w r : Nat) := p=«rebbi-eleazar-b-antigonos» ∧ (h≤w ∧ h≤r)

theorem first (h w r : Nat) : (after «rebbi-eleazar-b-antigonos» h w r ↔ h≤min w r) := by
  unfold after at *
  grind

theorem repair (h w r k : Nat) (x : after «rebbi-eleazar-b-antigonos» h w r) : (after «rebbi-eleazar-b-antigonos» (h+k) w r ↔ k≤w-h ∧ k≤r-h) := by
  unfold after at *
  grind

end Talmud.HavdalahOrdering
