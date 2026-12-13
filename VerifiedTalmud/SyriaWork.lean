import VerifiedTalmud.Catalog

namespace Talmud.SyriaWork
open Catalog
set_option autoImplicit false

def transfer (p : Person) (domestic syria : Prop) :=
  p = «rabbi-akiva» ∧ (domestic → syria)

theorem negative (l s : Prop) (h : transfer «rabbi-akiva» l s) (no : ¬s) : ¬l := by
  unfold transfer at *
  grind

theorem reverse : ∃ l s : Prop, transfer «rabbi-akiva» l s ∧ s ∧ ¬l := by
  exact ⟨False,True,by simp [transfer]⟩

end Talmud.SyriaWork
