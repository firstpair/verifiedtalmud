import VerifiedTalmud.Catalog

namespace Talmud.AlleyMinimum
open Catalog
set_option autoImplicit false

def supports (p : Person) (h e : Prop) := p=«rabbah-b-nachmani» ∧ (h ↔ e)

theorem locations (a b : Prop) (x : supports «rabbah-b-nachmani» a True) (y : supports «rabbah-b-nachmani» b False) : a ∧ ¬b ∧ ¬(a ↔ b) := by
  unfold supports at *
  grind

theorem compatible (e : Prop) : (∃ h : Prop, supports «rabbah-b-nachmani» h e) ∧ ¬(∃ h : Prop, supports «rabbah-b-nachmani» h e ∧ supports «rabbah-b-nachmani» h (¬e)) := by
  constructor
  · exact ⟨e,rfl,Iff.rfl⟩
  · rintro ⟨h,x,y⟩
    unfold supports at *
    grind

end Talmud.AlleyMinimum
