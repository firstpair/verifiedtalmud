import VerifiedTalmud.Catalog

namespace Talmud.NurseSelectionAccount
open Catalog
set_option autoImplicit false

def search (p : Person) (e h : Prop) := p=«moses» ∧ (¬e ∧ (e ∨ h))

theorem remaining (e h : Prop) (h₁ : search «moses» e h) : h ∧ ¬search «moses» h e := by
  unfold search at *
  grind

theorem limit : ¬(∀ e h : Prop, ¬e → search «moses» e h) := by
 intro k
 have t := k False False (by simp)
 simp [search] at t

end Talmud.NurseSelectionAccount
