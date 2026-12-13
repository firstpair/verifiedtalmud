import VerifiedTalmud.Catalog

namespace Talmud.MonetaryStudy
open Catalog
set_option autoImplicit false

def advice (p : Person) (w m s : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((w → m) ∧ (m → s))

theorem chain (w m s : Prop) (h : advice «rabbi-yishmael-b-elisha» w m s) (k : w) : m ∧ s := by
  unfold advice at *
  grind

theorem choice (w s : Prop) : (advice «rabbi-yishmael-b-elisha» w True s ∨ advice «rabbi-yishmael-b-elisha» w False s) ↔ (w → s) := by
  unfold advice at *
  grind

end Talmud.MonetaryStudy
