import VerifiedTalmud.Catalog

namespace Talmud.CitronAndPalm
open Catalog
set_option autoImplicit false

def episode (p : Person) (e h s : Prop) := p=«rabbi-akiva» ∧ (e ∧ s ∧ ¬h)

theorem scope (e h s : Prop) (x : episode «rabbi-akiva» e h s) : ¬(e → h) ∧ ¬(s → h) := by
  unfold episode at *
  grind

theorem ritual (e h s f : Prop) (x : episode «rabbi-akiva» e h s) : ((f → h) ↔ ¬f) ∧ ¬(e → f ∧ h) := by
  unfold episode at *
  grind

end Talmud.CitronAndPalm
