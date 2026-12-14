import VerifiedTalmud.Catalog

namespace Talmud.WineAndExtinguishing
open Catalog
set_option autoImplicit false

def route (p : Person) (f e b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((f ∨ b) ∧ (f → e) ∧ ¬e)

theorem basins (f e b : Prop) (x : route «rabbi-yehudah-b-ilai» f e b) : b ∧ ¬f := by
  unfold route at *
  grind

theorem other : ¬(∀ f e b : Prop, (f ∨ b) → ¬e → route «rabbi-yehudah-b-ilai» f e b) := by
 intro h
 have t := h True False False (by simp) (by simp)
 simp [route] at t

end Talmud.WineAndExtinguishing
