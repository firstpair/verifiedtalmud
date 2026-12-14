import VerifiedTalmud.Catalog

namespace Talmud.SongInTheCamp
open Catalog
set_option autoImplicit false

def episode (p : Person) (w r s : Prop) := p=«ahab» ∧ (w ∧ (w → r) ∧ (r → s))

theorem application (w r s : Prop) (h : episode «ahab» w r s) : r ∧ s := by
  unfold episode at *
  grind

theorem converse : ¬(∀ w r s : Prop, (w → r) → (r → s) → s → episode «ahab» w r s) := by
  intro h
  have t := h False False True (by simp) (by simp) trivial
  simp [episode] at t

end Talmud.SongInTheCamp
