import VerifiedTalmud.Catalog

namespace Talmud.GranaryBlessing
open Catalog
set_option autoImplicit false

def limitOfPrayer (p : Person) (b w c m : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (b → ¬(w ∨ c ∨ m))

theorem barrier (b w c m : Prop) (x : limitOfPrayer «rabbi-yishmael-b-elisha» b w c m) (h : w ∨ m) : ¬b := by
  unfold limitOfPrayer at *
  grind

theorem notPromise : limitOfPrayer «rabbi-yishmael-b-elisha» False False False False ∧ limitOfPrayer «rabbi-yishmael-b-elisha» True False False False := by
  unfold limitOfPrayer at *
  grind

end Talmud.GranaryBlessing
